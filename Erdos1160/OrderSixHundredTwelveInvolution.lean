module

public import Erdos1160.OrderSixHundredTwelveNormalizerAction

import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Tactic.NormNum

/-!
# The negation involution in the order-612 permutation action

Negation on the seventeen affine points, extended to fix infinity, has
one further fixed point and eight two-cycles. Swapping the two fixed
points pairs the two possible images of infinity in its centralizer.
-/

@[expose] public section

namespace Erdos1160

open Equiv

private theorem inversion_none : order612_inversion none = none := rfl

private theorem inversion_some (x : ZMod 17) :
    order612_inversion (some x) = some (-x) := rfl

private theorem order612_inversion_sq : order612_inversion ^ 2 = 1 := by
  apply Equiv.ext
  intro x
  cases x with
  | none => rfl
  | some x =>
      change some (-(-x)) = some x
      rw [neg_neg]

private theorem order612_inversion_cycleType :
    order612_inversion.cycleType = Multiset.replicate 8 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsupp : order612_inversion.support.card = 16 := by decide +kernel
  have htype := Perm.cycleType_of_pow_prime_eq_one order612_inversion_sq
  have hsum := order612_inversion.sum_cycleType
  rw [htype, Multiset.sum_replicate, nsmul_eq_mul, hsupp] at hsum
  change order612_inversion.cycleType.card * 2 = 16 at hsum
  have hsize : order612_inversion.cycleType.card = 8 := by omega
  simpa only [hsize] using htype

/-- At most `8! * 2^8` permutations commute with negation and send infinity to zero. -/
theorem order612_swap_centralizer_le :
    Nat.card {σ : Perm (Option (ZMod 17)) // Commute σ order612_inversion ∧ σ none = some 0} ≤ 10321920 := by
  let S := {σ : Perm (Option (ZMod 17)) // Commute σ order612_inversion ∧ σ none = some 0}
  let C := Subgroup.centralizer ({order612_inversion} : Set (Perm (Option (ZMod 17))))
  have hC : Nat.card C = 20643840 := by
    change Nat.card (Subgroup.centralizer {order612_inversion}) = 20643840
    rw [Perm.nat_card_centralizer, order612_inversion_cycleType, Fintype.card_option, ZMod.card]
    norm_num [Multiset.replicate_succ, Nat.factorial]
  let τ : Perm (Option (ZMod 17)) := Equiv.swap none (some 0)
  have hτ : Commute τ order612_inversion := by
    change τ * order612_inversion = order612_inversion * τ
    simpa [τ, inversion_none, inversion_some] using
      (Equiv.mul_swap_eq_swap_mul order612_inversion none (some 0)).symm
  let f (b : Bool) (σ : S) : Perm (Option (ZMod 17)) := if b then σ.1 else τ * σ.1
  have hcomm (b : Bool) (σ : S) : Commute (f b σ) order612_inversion := by
    cases b
    · exact hτ.mul_left σ.property.1
    · exact σ.property.1
  have hflag (b : Bool) (σ : S) : (f b σ none).isSome = b := by
    cases b
    · change (τ (σ.1 none)).isSome = false
      exact (congrArg (fun x => (τ x).isSome) σ.property.2).trans
        (congrArg Option.isSome (Equiv.swap_apply_right (none : Option (ZMod 17)) (some 0)))
    · change (σ.1 none).isSome = true
      exact congrArg Option.isSome σ.property.2
  let encode (p : Bool × S) : C :=
    ⟨f p.1 p.2, Subgroup.mem_centralizer_singleton_iff.mpr (hcomm p.1 p.2)⟩
  have hencode : Function.Injective encode := by
    rintro ⟨b, σ⟩ ⟨c, ψ⟩ h
    have he := congrArg (fun g : C => (g : Perm (Option (ZMod 17)))) h
    change f b σ = f c ψ at he
    have hbc : b = c := by
      simpa only [hflag] using congrArg (fun g : Perm (Option (ZMod 17)) => (g none).isSome) he
    subst c
    refine Prod.ext rfl (Subtype.ext ?_)
    cases b
    · exact mul_left_cancel (show τ * σ.1 = τ * ψ.1 from he)
    · exact he
  have hcard := Nat.card_le_card_of_injective encode hencode
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, hC] at hcard
  exact (show Nat.card S ≤ 10321920 by omega)

/-- The permutations that exchange infinity and zero and commute with inversion. -/
def order612MoverPermutations : Set (Perm (Option (ZMod 17))) :=
  {t | t none = some 0 ∧ t (some 0) = none ∧ t * order612_inversion = order612_inversion * t}

/-- At most `8! * 2^8` permutations can exchange the two fixed points and commute with inversion. -/
theorem card_order612MoverPermutations_le : Nat.card order612MoverPermutations ≤ 10321920 := by
  let S := {σ : Perm (Option (ZMod 17)) // Commute σ order612_inversion ∧ σ none = some 0}
  let f (t : order612MoverPermutations) : S := ⟨t.1, t.2.2.2, t.2.1⟩
  have hf : Function.Injective f := by
    intro t u h
    exact Subtype.ext (congrArg (fun σ : S => (σ : Perm (Option (ZMod 17)))) h)
  exact (Nat.card_le_card_of_injective f hf).trans order612_swap_centralizer_le

end Erdos1160

/-- info: 'Erdos1160.card_order612MoverPermutations_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_order612MoverPermutations_le
