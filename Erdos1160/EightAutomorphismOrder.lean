module

public import Mathlib.Data.Finite.Perm
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.NormNum

@[expose] public section

open MulAction

namespace Erdos1160

/-- A three-group acting nontrivially by automorphisms of an eight-element
group has exactly two common fixed points. -/
theorem card_three_action_fixed_points_order_eight {A P : Type*} [Group A] [Finite A]
    [Group P] [Finite P] [MulDistribMulAction A P] (hA : IsPGroup 3 A)
    (hP : Nat.card P = 8) (hmove : ∃ a : A, ∃ x : P, a • x ≠ x) :
    Nat.card (fixedPoints A P) = 2 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨a, x, hx⟩ := hmove
  have hne : fixedPoints A P ≠ Set.univ := by
    intro h
    have hfix : x ∈ fixedPoints A P := by rw [h]; exact Set.mem_univ _
    exact hx (hfix a)
  have hlt : Nat.card (fixedPoints A P) < 8 := by
    rw [Nat.card_coe_set_eq, ← hP]
    exact Set.ncard_lt_card hne
  have hmod := hA.card_modEq_card_fixedPoints P
  rw [hP] at hmod
  have hpos : 0 < Nat.card (fixedPoints A P) := Nat.card_pos (α := FixedPoints.subgroup A P)
  have hdiv : Nat.card (fixedPoints A P) ∣ 8 := hP ▸ (FixedPoints.subgroup A P).card_subgroup_dvd_card
  have hcases : Nat.card (fixedPoints A P) = 2 ∨ Nat.card (fixedPoints A P) = 5 := by
    change 8 % 3 = Nat.card (fixedPoints A P) % 3 at hmod
    omega
  exact hcases.resolve_right fun h => (by decide : ¬ 5 ∣ (8 : ℕ)) (h ▸ hdiv)

private theorem faithful_action_moves_point {A P : Type*} [Group A] [MulAction A P]
    [FaithfulSMul A P] [Nontrivial A] : ∃ a : A, ∃ x : P, a • x ≠ x := by
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  refine ⟨a, ?_⟩
  by_contra! h
  exact ha (FaithfulSMul.eq_of_smul_eq_smul fun x => (h x).trans (one_smul A x).symm)

private theorem exponent_le_one_of_three_pow_le_eight {d : ℕ} (h : 3 ^ d ≤ 8) : d ≤ 1 := by
  by_contra! hn
  have h9 := Nat.pow_le_pow_right (by decide : 0 < 3) (show 2 ≤ d by omega)
  omega

/-- Any faithful three-group of automorphisms of an eight-element group has
order at most three. -/
theorem card_three_automorphism_group_order_eight {A P : Type*} [Group A] [Finite A]
    [Group P] [Finite P] [MulDistribMulAction A P] [FaithfulSMul A P]
    (hA : IsPGroup 3 A) (hP : Nat.card P = 8) : Nat.card A ≤ 3 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  by_contra! hlarge
  let : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨a, x, hx⟩ := faithful_action_moves_point (A := A) (P := P)
  let O := orbit A x
  let : Fintype O := Fintype.ofFinite _
  have hOlarge : Nat.card O ≤ 8 := hP ▸ Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  obtain ⟨d, hd⟩ := hA.card_orbit x
  have hd1 := exponent_le_one_of_three_pow_le_eight (hd ▸ hOlarge)
  have hd0 : d ≠ 0 := by
    intro he
    have hcard : Fintype.card (orbit A x) = 1 := by
      rw [Fintype.card_eq_nat_card, hd, he, pow_zero]
    exact hx ((mem_fixedPoints_iff_card_orbit_eq_one.mpr hcard) a)
  have hO : Nat.card O = 3 := by rw [hd, show d = 1 by omega, pow_one]
  let f := toPermHom A O
  have hker : f.ker = ⊥ := by
    by_contra! hne
    let : Nontrivial f.ker := (Subgroup.nontrivial_iff_ne_bot f.ker).mpr hne
    have hfixed := card_three_action_fixed_points_order_eight
      (hA.to_subgroup f.ker) hP (faithful_action_moves_point (A := f.ker) (P := P))
    have hsub : O ⊆ fixedPoints f.ker P := by
      intro y hy q
      have hq := congrArg (fun b : Equiv.Perm O => b ⟨y, hy⟩) (MonoidHom.mem_ker.mp q.property)
      exact congrArg Subtype.val hq
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, hO, hfixed] at hle
    omega
  have hf := f.ker_eq_bot_iff.mp hker
  have hdiv := Subgroup.card_dvd_of_injective f hf
  rw [Nat.card_perm, hO] at hdiv
  have hAle : Nat.card A ≤ 8 := (Nat.le_of_dvd (by decide) hdiv).trans (by decide)
  obtain ⟨d', hd'⟩ := hA.exists_card_eq
  have hd'1 := exponent_le_one_of_three_pow_le_eight (hd' ▸ hAle)
  exact (not_le.mpr hlarge) (hd'.symm ▸ (Nat.pow_le_pow_right (by decide : 0 < 3) hd'1))

/-- The automorphism group of a group of order eight has no Sylow subgroup
of order nine at the prime three. -/
theorem nine_not_dvd_card_mulAut_order_eight {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 8) : ¬ 9 ∣ Nat.card (MulAut P) := by
  intro h9
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Finite (MulAut P) := Finite.of_injective (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
  let Q : Sylow 3 (MulAut P) := Classical.choice inferInstance
  have hQ := card_three_automorphism_group_order_eight (A := Q) Q.isPGroup' hP
  have hQ9 : 3 ^ 2 ∣ Nat.card Q := Q.pow_dvd_card_of_pow_dvd_card h9
  have hmin := Nat.le_of_dvd Nat.card_pos hQ9
  omega

end Erdos1160

/-- info: 'Erdos1160.nine_not_dvd_card_mulAut_order_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.nine_not_dvd_card_mulAut_order_eight
