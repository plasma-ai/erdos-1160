module

public import Erdos1160.FrattiniCoordinates
import Erdos1160.EightAutomorphismOrder
import Erdos1160.QuaternionFrattiniExclusion
import Mathlib.GroupTheory.GroupAction.FixedPoints
import all Erdos1160.Order1536RankFiveFrattiniRotation

/-!
# Cubic rotations on order-eight Frattini subgroups

For a rank-five group of order 256, a cubic automorphism either fixes the
Frattini subgroup pointwise or fixes exactly two of its elements.
-/

@[expose] public section

open MulAction

namespace Erdos1160

private theorem orderOf_frattini_restriction_eq_three_of_moved
    {N : Type*} [Group N] (a : MulAut N) (ha : a ^ 3 = 1)
    (hmove : ∃ x : frattini N, a (x : N) ≠ (x : N)) :
    orderOf (MulAut.characteristic (frattini N) a) = 3 := by
  let f := MulAut.characteristic (frattini N)
  have hcube : f a ^ 3 = 1 := by rw [← map_pow, ha, map_one]
  have hne : f a ≠ 1 := by
    obtain ⟨x, hx⟩ := hmove
    intro he
    exact hx (congrArg Subtype.val (DFunLike.congr_fun he x))
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact orderOf_eq_prime hcube hne

/-- A cubic automorphism of a rank-five group of order 256 either fixes its
Frattini subgroup pointwise or fixes exactly two elements there. -/
theorem order256_rank_five_frattini_cubic_fixed_split
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 256) (hr : Group.rank N = 5)
    (a : MulAut N) (ha : a ^ 3 = 1) :
    (∀ x : frattini N, a (x : N) = (x : N)) ∨
      Nat.card {x : frattini N // a (x : N) = (x : N)} = 2 := by
  classical
  by_cases h : ∀ x : frattini N, a (x : N) = (x : N)
  · exact Or.inl h
  have hne := not_forall.mp h
  let b := MulAut.characteristic (frattini N) a
  let A := Subgroup.zpowers b
  have hb : orderOf b = 3 := orderOf_frattini_restriction_eq_three_of_moved a ha hne
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hA : IsPGroup 3 A := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hb, pow_one])
  have hmove : ∃ c : A, ∃ x : frattini N, c • x ≠ x := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨⟨b, Subgroup.mem_zpowers b⟩, x, fun he => hx (congrArg Subtype.val he)⟩
  have hcard := card_three_action_fixed_points_order_eight hA
    (card_frattini_order256_rank_five hN hr) hmove
  have hfixed (x : frattini N) : x ∈ fixedPoints A (frattini N) ↔ a (x : N) = (x : N) := by
    constructor
    · intro hx
      exact congrArg Subtype.val (hx ⟨b, Subgroup.mem_zpowers b⟩)
    · intro hx c
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.mp c.property
      change (c : MulAut (frattini N)) x = x
      rw [← hi]
      exact mem_fixedBy_zpow (show x ∈ fixedBy (frattini N) b from Subtype.ext hx) i
  exact Or.inr ((Nat.card_congr (Equiv.subtypeEquivRight hfixed)).symm.trans hcard)

/-- If a cubic automorphism of a rank-five group of order 256 fixes two
Frattini elements, the Frattini subgroup is elementary abelian. -/
theorem order256_rank_five_frattini_elementary_of_two_fixed
    {N : Type} [Group N] [Finite N] (hN : Nat.card N = 256) (hr : Group.rank N = 5)
    (a : MulAut N) (ha : a ^ 3 = 1)
    (hF : Nat.card {x : frattini N // a (x : N) = (x : N)} = 2) :
    Nonempty (frattini N ≃* Multiplicative (Fin 3 → ZMod 2)) := by
  let b := MulAut.characteristic (frattini N) a
  have hΦ := card_frattini_order256_rank_five hN hr
  have hmove : ∃ x : frattini N, a (x : N) ≠ (x : N) := by
    by_contra! h
    let f (x : frattini N) : {x : frattini N // a (x : N) = (x : N)} := ⟨x, h x⟩
    have hc := Nat.card_le_card_of_injective f
      (fun x y hxy => congrArg Subtype.val hxy)
    rw [hΦ, hF] at hc
    omega
  have hb : orderOf b = 3 := orderOf_frattini_restriction_eq_three_of_moved a ha hmove
  rcases order_eight_models (frattini N) hΦ with e | e | e | e | e
  · obtain ⟨e⟩ := e
    exact (three_not_dvd_card_mulAut_cyclic_eight
      (three_dvd_card_mulAut_of_equiv_of_order_three e b hb)).elim
  · obtain ⟨e⟩ := e
    exact (three_not_dvd_card_mulAut_cyclic_four_times_two
      (three_dvd_card_mulAut_of_equiv_of_order_three e b hb)).elim
  · exact e
  · obtain ⟨e⟩ := e
    exact (three_not_dvd_card_mulAut_dihedral_four
      (three_dvd_card_mulAut_of_equiv_of_order_three e b hb)).elim
  · obtain ⟨e⟩ := e
    have hp := IsPGroup.of_card (p := 2) (n := 8) hN
    exact (frattini_not_quaternion_of_isPGroup_two hp ⟨e.symm⟩).elim

end Erdos1160

/-- info: 'Erdos1160.order256_rank_five_frattini_cubic_fixed_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order256_rank_five_frattini_cubic_fixed_split

/-- info: 'Erdos1160.order256_rank_five_frattini_elementary_of_two_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order256_rank_five_frattini_elementary_of_two_fixed
