module

public import Erdos1160.NormalAbelianHallCount
public import Erdos1160.SplitActionCount

import Erdos1160.OrderFortyEightNormalThree
import Erdos1160.OrderOneTwentyFiveCount
import Erdos1160.OrderSixteenPrimeActions
import Erdos1160.QuinaryFrattini
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Split counts at order two thousand
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private theorem gWith_order_two_thousand_normal_hall_le {k m B : ℕ} (hkm : k * m = 2000)
    (hcop : k.Coprime m)
    (hB : ∀ N Q : FiniteGrp.{0}, Nat.card N = k → Nat.card Q = m →
      gWith (HasSplitPresentation N Q) 2000 ≤ B) :
    gWith (HasNormalSubgroupWith (fun _ => True) k) 2000 ≤ g k * (g m * B) := by
  refine (Set.ncard_le_ncard ?_ (classesWith_finite _ _)).trans
    (gWith_split_le_of_kernel_and_complement_bounds k m 2000 B
      (fun _ => True) (fun _ _ _ _ => trivial) (fun N Q hN hQ _ => hB N Q hN hQ))
  rintro _ ⟨G, ⟨hG, N, hn, _, hN⟩, rfl⟩
  let : N.Normal := hn
  have hindex : N.index = m := by
    have h := N.card_mul_index
    rw [hG, hN, ← hkm] at h
    exact Nat.eq_of_mul_eq_mul_left (hN ▸ Nat.card_pos) h
  obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime (hN.symm ▸ hindex.symm ▸ hcop)
  exact ⟨G, ⟨hG, FiniteGrp.of N, hN, FiniteGrp.of Q, hQ.symm.index_eq_card.symm.trans hindex,
    trivial, _, ⟨(SemidirectProduct.mulEquivSubgroup hQ).symm⟩⟩, rfl⟩

/-- Groups of order 2000 with a normal Sylow five subgroup fit the split count. -/
theorem gWith_order_two_thousand_normal_five_le :
    gWith (HasNormalSubgroupWith (fun _ => True) 125) 2000 ≤ 18790481920 := by
  have h := gWith_order_two_thousand_normal_hall_le (k := 125) (m := 16) (B := 128 ^ 4)
    (by decide) (by decide) (fun N Q hN hQ => by
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let S : Sylow 2 (MulAut N) := Classical.choice inferInstance
      exact gWith_split_le_of_sylow_aut N Q 2000 128 4 (IsPGroup.of_card (n := 4) hQ)
        (rank_le_of_card_prime_pow Q Nat.prime_two hQ) S
        (card_sylow_two_mulAut_order_one_hundred_twenty_five_le hN S) (by decide))
  exact h.trans (Nat.mul_le_mul g_one_hundred_twenty_five_le_five
    (Nat.mul_le_mul_right _ g_sixteen_le_fourteen))

/-- Groups of order 2000 with a normal Sylow two subgroup fit the reverse split count. -/
theorem gWith_order_two_thousand_normal_two_le :
    gWith (HasNormalSubgroupWith (fun _ => True) 16) 2000 ≤ 8750 := by
  have h := gWith_order_two_thousand_normal_hall_le (k := 16) (m := 125) (B := 5 ^ 3)
    (by decide) (by decide) (fun N Q hN hQ => by
      let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      let S : Sylow 5 (MulAut N) := Classical.choice inferInstance
      obtain ⟨d, hd⟩ := S.isPGroup'.exists_card_eq
      have hD : d ≤ 1 := by
        by_contra! hh
        exact twenty_five_not_dvd_card_mulAut_order_sixteen hN
          ((hd.symm ▸ pow_dvd_pow 5 (show 2 ≤ d by omega)).trans S.toSubgroup.card_subgroup_dvd_card)
      have hS : Nat.card S ≤ 5 := by
        rw [hd, ← pow_one 5]
        exact Nat.pow_le_pow_right (by decide : 0 < 5) hD
      exact gWith_split_le_of_sylow_aut N Q 2000 5 3 (IsPGroup.of_card (n := 3) hQ)
        (rank_le_of_card_prime_pow Q Nat.prime_five hQ) S hS (by decide))
  exact h.trans (Nat.mul_le_mul g_sixteen_le_fourteen
    (Nat.mul_le_mul_right _ g_one_hundred_twenty_five_le_five))

end Erdos1160

/-- info: 'Erdos1160.gWith_order_two_thousand_normal_five_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order_two_thousand_normal_five_le

/-- info: 'Erdos1160.gWith_order_two_thousand_normal_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order_two_thousand_normal_two_le
