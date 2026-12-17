module

public import Erdos1160.NormalPrime

import Erdos1160.OrderEight
import Erdos1160.OrderFortyNineComplementActions
import Erdos1160.OrderFortyNineEightPointSylow
import Erdos1160.OrderSixtyNormalFive
import Erdos1160.OrderTwoHundredEighty
import all Erdos1160.OrderThreeHundredSixtyNormalPrime
import Erdos1160.PrimeCofactor

/-!
# Groups of order 1960

One or eight Sylow seven subgroups give a normal subgroup of order
seven or forty-nine. The two counts use extensions over order 280 and
split extensions over order 40, respectively.
-/

@[expose] public section

namespace Erdos1160

private theorem gWith_normal_seven_order_one_thousand_nine_hundred_sixty_le :
    gWith (HasNormalPrime 7) 1960 ≤ 798000 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have h := normal_prime_le_of_fixed_quotient_bound 7 280 280 fun Q hQ => by
    let P : Sylow 7 Q := default
    obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
      (a := 1) (k := 40) hQ (by decide)
    have hA : Nat.card (Q →* MulAut (CyclicPrime 7)) ≤ 40 :=
      (card_actions_on_prime_le_index_of_coprime 7 (P : Subgroup Q)
        (by rw [hP]; decide)).trans_eq hi
    have he := prime_kernel_extensions_le_of_sylow_restriction 7 40 1 40 Q hQ (by decide) hA
    have hnum : 40 * 7 ^ ((1 : ℕ) + 1).choose 2 = 280 := by decide
    simpa only [hQ, hnum] using he
  exact h.trans (Nat.mul_le_mul_left 280 g_two_hundred_eighty_le)

private theorem gWith_normal_forty_nine_order_one_thousand_nine_hundred_sixty_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 49) 1960 ≤
      5284823040 := by
  have h := gWith_normal_forty_nine_le_of_complement_factorization (c := 40)
    (by decide) (by decide +kernel) (by decide +kernel)
  have hg40 : g 40 ≤ 40 := g_forty_le.trans (Nat.mul_le_mul_left 8 g_eight_le_five)
  exact h.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hg40))

/-- There are at most 5,285,621,040 isomorphism classes of groups of order 1960. -/
theorem g_one_thousand_nine_hundred_sixty_le : g 1960 ≤ 5285621040 := by
  let A := classesWith (HasNormalPrime 7) 1960
  let B := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 49) 1960
  have htest : ∀ d : Fin 41, d.val ∣ 40 → d.val ≡ 1 [MOD 7] → d.val = 1 ∨ d.val = 8 := by
    decide +kernel
  have hcount (d : ℕ) (hd : d ∣ 40) (hm : d ≡ 1 [MOD 7]) : d = 1 ∨ d = 8 :=
    htest ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hm
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 1960} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨N, hN, h | h⟩ :=
      exists_normal_seven_or_forty_nine_of_sylow_counts (m := 40) hG (by decide) hcount
    · exact Or.inl ⟨G, ⟨hG, N, hN, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, N, hN, h⟩, rfl⟩
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add gWith_normal_seven_order_one_thousand_nine_hundred_sixty_le
      gWith_normal_forty_nine_order_one_thousand_nine_hundred_sixty_le

/--
info: 'Erdos1160.g_one_thousand_nine_hundred_sixty_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_one_thousand_nine_hundred_sixty_le

end Erdos1160
