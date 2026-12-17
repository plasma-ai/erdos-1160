module

public import Erdos1160.DihedralExtensionCount
public import Mathlib.GroupTheory.PGroup

import Mathlib.Tactic.Group

/-!
# Fixed points of the rotation action

The square of a normalized reflection lift lies in the kernel and is fixed by
the rotation. A nontrivial action of order three on a finite group of order
`2 ^ a` has at most `2 ^ (a - 2)` fixed points.
-/

@[expose] public section

namespace GroupExtension.DihedralLifts

variable {N E : Type*} [Group N] [Group E]
variable {S : GroupExtension N E (DihedralGroup 3)}

/-- The reflection square is fixed under conjugation by the rotation lift. -/
theorem rotation_fixes_square (d : S.DihedralLifts) :
    S.conjAct d.rotation d.square = d.square := by
  have hs : S.inl d.square = d.reflection ^ 2 := by
    apply Function.invFun_eq
    rw [← MonoidHom.mem_range, S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker,
      map_pow, d.rightHom_reflection, sq, DihedralGroup.sr_mul_self]
  have hr : d.reflection ^ 2 * d.rotation * (d.reflection ^ 2)⁻¹ = d.rotation := calc
    _ = d.reflection * (d.reflection * d.rotation * d.reflection⁻¹) * d.reflection⁻¹ := by
      simp only [pow_two]
      group
    _ = d.reflection * d.rotation⁻¹ * d.reflection⁻¹ := by rw [d.conjugation]
    _ = (d.reflection * d.rotation * d.reflection⁻¹)⁻¹ := by group
    _ = _ := by rw [d.conjugation, inv_inv]
  apply S.inl_injective
  rw [S.inl_conjAct_comm, hs, ← mul_inv_eq_iff_eq_mul.mp hr, mul_inv_cancel_right]

end GroupExtension.DihedralLifts

namespace Erdos1160

/-- A nontrivial automorphism with cube one fixes at most one quarter of a finite
two-group. The fixed-point congruence modulo three rules out index two. -/
theorem card_fixed_by_cube_le_two_pow_sub_two {N : Type*} [Group N] [Finite N] {a : ℕ}
    (hN : Nat.card N = 2 ^ a) (f : MulAut N) (hc : f ^ 3 = 1) (hf : f ≠ 1) :
    Nat.card {x : N // f x = x} ≤ 2 ^ (a - 2) := by
  let R := Subgroup.zpowers f
  let F := FixedPoints.subgroup R N
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hR : IsPGroup 3 R := by
    apply IsPGroup.of_card (n := 1)
    rw [Nat.card_zpowers, orderOf_eq_prime hc hf, pow_one]
  have hF (x : N) : x ∈ F ↔ f x = x := by
    change (∀ g : R, g • x = x) ↔ f x = x
    constructor
    · intro h
      exact h ⟨f, Subgroup.mem_zpowers f⟩
    · intro h g
      have hRle : R ≤ MulAction.stabilizer (MulAut N) x :=
        Subgroup.zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr h)
      exact MulAction.mem_stabilizer_iff.mp (hRle g.property)
  have hproper : F ≠ ⊤ := by
    intro h
    apply hf
    ext x
    apply (hF x).mp
    rw [h]
    exact Subgroup.mem_top x
  obtain ⟨b, hba, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (hN ▸ F.card_subgroup_dvd_card)
  have hlt : b < a := by
    refine lt_of_le_of_ne hba ?_
    intro h
    exact hproper (F.eq_top_of_card_eq (by rw [hb, h, hN]))
  have hmod := hR.card_modEq_card_fixedPoints N
  change Nat.card N ≡ Nat.card F [MOD 3] at hmod
  rw [hN, hb] at hmod
  have hgap : b + 1 ≠ a := by
    intro h
    have hsum : 2 ^ b + 2 ^ b ≡ 2 ^ b + 0 [MOD 3] := by
      simpa only [← h, pow_succ, Nat.mul_two, Nat.add_zero] using hmod
    have hdiv : 3 ∣ 2 ^ b :=
      Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' (2 ^ b) hsum)
    exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hdiv)
  calc
    Nat.card {x : N // f x = x} = Nat.card F :=
      Nat.card_congr (Equiv.subtypeEquivRight hF).symm
    _ = 2 ^ b := hb
    _ ≤ 2 ^ (a - 2) := Nat.pow_le_pow_right (by decide) (by omega)

end Erdos1160

/-- info: 'GroupExtension.DihedralLifts.rotation_fixes_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms GroupExtension.DihedralLifts.rotation_fixes_square

/-- info: 'Erdos1160.card_fixed_by_cube_le_two_pow_sub_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_fixed_by_cube_le_two_pow_sub_two
