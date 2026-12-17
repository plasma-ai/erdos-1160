module

public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.OrderOneHundredEightNormalCount
import Erdos1160.OrderSixtyFourCount
import Erdos1160.OrderTwentySeven
import Erdos1160.FrattiniSylowThree
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.SplitActionCount
import all Erdos1160.FullIndexPrimeSylowCount
import all Erdos1160.OrderTwoHundredSixteenNormal

/-!
# Groups of order 1728 with a normal Sylow subgroup

Each normal Sylow family splits. A Sylow subgroup of the kernel
automorphism group supplies the action bound.
-/

@[expose] public section

namespace Erdos1160

private theorem normal_hall_splits_count {k m B : ℕ}
    (hk : 0 < k) (hcop : k.Coprime m)
    (hB : ∀ N Q : FiniteGrp.{0}, Nat.card N = k → Nat.card Q = m →
      gWith (HasSplitPresentation N Q) (k * m) ≤ B) :
    gWith (fun G => ∃ K : Subgroup G, K.Normal ∧ Nat.card K = k) (k * m) ≤ g k * (g m * B) := by
  let R (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = k ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = m ∧ True ∧ HasSplitPresentation N Q E
  have hcover : classesWith (fun G => ∃ K : Subgroup G, K.Normal ∧ Nat.card K = k) (k * m) ⊆
      classesWith R (k * m) := by
    rintro _ ⟨G, ⟨hG, K, hn, hK⟩, rfl⟩
    let : K.Normal := hn
    have hindex : K.index = m := by
      have hc := K.card_mul_index
      rw [hG, hK] at hc
      exact Nat.eq_of_mul_eq_mul_left hk hc
    obtain ⟨Q, hQ⟩ := Subgroup.exists_right_complement'_of_coprime
      (show Nat.Coprime (Nat.card K) K.index by simpa only [hK, hindex] using hcop)
    exact ⟨G, ⟨hG, FiniteGrp.of K, hK, FiniteGrp.of Q,
      hQ.symm.index_eq_card.symm.trans hindex, trivial, _,
      ⟨(SemidirectProduct.mulEquivSubgroup hQ).symm⟩⟩, rfl⟩
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    (gWith_split_le_of_kernel_and_complement_bounds k m (k * m) B (fun _ => True)
      (fun _ _ _ _ => trivial) (fun N Q hN hQ _ => hB N Q hN hQ))

/-- At most 2,837,894,940 order-1728 classes have normal Sylow two. -/
theorem order1728_normal_two_le : gWith HasNormalSylowTwo 1728 ≤ 2837894940 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let R (E : FiniteGrp.{0}) := ∃ N : Subgroup E, N.Normal ∧ Nat.card N = 64
  have hcover : classesWith HasNormalSylowTwo 1728 ⊆ classesWith R 1728 := by
    rintro _ ⟨G, ⟨hG, P, hn⟩, rfl⟩
    exact ⟨G, ⟨hG, P, hn,
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 6) (k := 27) hG (by decide)).1⟩, rfl⟩
  have hbound (N Q : FiniteGrp.{0}) (hN : Nat.card N = 64) (hQ : Nat.card Q = 27) :
      gWith (HasSplitPresentation N Q) 1728 ≤ 81 ^ 3 := by
    let : Finite (MulAut N) := Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let S : Sylow 3 (MulAut N) := default
    have hR := rank_le_of_card_two_pow N (a := 6) hN
    have hweights : ∀ d : Fin 7, 3 ^ (d.val / 2 + (d.val / 2).factorial.factorization 3) ≤ 81 := by
      decide +kernel
    have hS := (Nat.le_of_dvd (by positivity) (card_sylow_three_mulAut_dvd_three_pow_frattini
      (IsPGroup.of_card (n := 6) hN) S)).trans (hweights ⟨Group.rank N, Nat.lt_succ_of_le hR⟩)
    have hQr : Group.rank Q ≤ 3 := by
      have he := rank_le_prime_factor_length Q
      rw [hQ] at he
      exact he.trans (by decide +kernel)
    exact gWith_split_le_of_sylow_aut N Q 1728 81 3 (IsPGroup.of_card (n := 3) hQ) hQr S hS (by decide)
  calc
    _ ≤ gWith R 1728 := Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ g 64 * (g 27 * 81 ^ 3) := normal_hall_splits_count (by decide) (by decide) hbound
    _ ≤ 2837894940 := by
      rw [g_twenty_seven]
      exact Nat.mul_le_mul_right _ g_sixty_four_le_1068

/-- At most 5,733,781,340,160 order-1728 classes have normal Sylow three. -/
theorem order1728_normal_twenty_seven_le : gWith HasNormalOrderTwentySeven 1728 ≤ 5733781340160 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hbound (N Q : FiniteGrp.{0}) (hN : Nat.card N = 27) (hQ : Nat.card Q = 64) :
      gWith (HasSplitPresentation N Q) 1728 ≤ 32 ^ 6 := by
    let : Finite (MulAut N) := Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let S : Sylow 2 (MulAut N) := default
    exact gWith_split_le_of_sylow_aut N Q 1728 32 6 (IsPGroup.of_card (n := 6) hQ)
      (rank_le_of_card_two_pow Q (a := 6) hQ) S (sylow_action_bounds_order_twenty_seven hN S).1.1
      (by decide)
  calc
    _ ≤ g 27 * (g 64 * 32 ^ 6) := normal_hall_splits_count (by decide) (by decide) hbound
    _ ≤ 5733781340160 := by
      rw [g_twenty_seven]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ g_sixty_four_le_1068)

end Erdos1160

/-- info: 'Erdos1160.order1728_normal_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1728_normal_two_le

/-- info: 'Erdos1160.order1728_normal_twenty_seven_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1728_normal_twenty_seven_le
