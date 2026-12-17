module

public import Erdos1160.SplitActionCount

import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.FrattiniSylowThree
import all Erdos1160.Order144NormalNine

/-!
# Actions of groups of order eight

A group of order eight has rank at most two or is elementary abelian.
In the elementary case each generator maps to a square-one element.
-/

@[expose] public section

namespace Erdos1160

private theorem order_eight_rank_three_sq_eq_one {P : Type} [Group P] [Finite P]
    (hP : Nat.card P = 8) (hrank : Group.rank P = 3) (x : P) : x ^ 2 = 1 := by
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 3) hP
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  have hsize : Nat.card P = Nat.card (P ⧸ frattini P) := by
    rw [card_frattini_quotient_two_pow_rank hp, hrank, hP]
    decide
  let q := QuotientGroup.mk' (frattini P)
  have hbij : Function.Bijective q :=
    (Nat.bijective_iff_surjective_and_card q).mpr ⟨QuotientGroup.mk'_surjective _, hsize⟩
  let u := (MulEquiv.ofBijective q hbij).trans e
  apply u.injective
  rw [map_pow, map_one, pow_two]
  apply Multiplicative.toAdd.injective
  funext i
  change (u x).toAdd i + (u x).toAdd i = 0
  exact (by decide +kernel : ∀ a : ZMod 2, a + a = 0) _

/-- The number of homomorphisms from an order-eight group is bounded by
the size of the target squared or the number of square-one values cubed. -/
theorem card_hom_from_order_eight_le_of_sq_eq_one {P S : Type}
    [Group P] [Finite P] [Group S] [Finite S] {b c : ℕ} (hP : Nat.card P = 8)
    (hb : Nat.card S ≤ b) (hc : Nat.card {x : S // x ^ 2 = 1} ≤ c) :
    Nat.card (P →* S) ≤ max (b ^ 2) (c ^ 3) := by
  by_cases hr : Group.rank P ≤ 2
  · have hbpos : 0 < b := Nat.card_pos.trans_le hb
    exact card_monoidHom_le_card_pow_rank.trans
      ((Nat.pow_le_pow_left hb _).trans ((Nat.pow_le_pow_right hbpos hr).trans (le_max_left _ _)))
  · have hR : Group.rank P = 3 := by
      have h := rank_le_of_card_two_pow P (a := 3) hP
      omega
    calc
      _ ≤ Nat.card {x : S // x ^ 2 = 1} ^ Group.rank P :=
        card_square_one_action_hom_le (order_eight_rank_three_sq_eq_one hP hR)
      _ ≤ c ^ Group.rank P := Nat.pow_le_pow_left hc _
      _ ≤ max (b ^ 2) (c ^ 3) := by rw [hR]; exact le_max_right _ _

end Erdos1160

/-- info: 'Erdos1160.card_hom_from_order_eight_le_of_sq_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_hom_from_order_eight_le_of_sq_eq_one
