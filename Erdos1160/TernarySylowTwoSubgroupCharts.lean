module

public import Erdos1160.TernarySylowTwoWords
import all Erdos1160.TernarySylowTwoMatrices
import all Erdos1160.TernarySylowTwoWords
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Subgroup charts for the ternary plane Sylow two group

The rotations in a subgroup form a cyclic group. Any remaining elements
lie in a single coset of that cyclic group, represented by a code whose
second coordinate is true.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private theorem rotation_pow_eight (r : Fin 8) :
    ternaryCodePow (r, false) 8 = ternaryCodeOne := by
  revert r
  decide +kernel

private theorem mem_ternaryCycleCodes_iff (r : Fin 8) (a : Code) :
    a ∈ ternaryCycleCodes r ↔ codeEquiv a ∈ Subgroup.zpowers (codeEquiv (r, false)) := by
  constructor
  · intro ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact Subgroup.mem_zpowers_iff.mpr
      ⟨(i.val : ℤ), by rw [zpow_natCast, ternaryCodeEquiv_pow]⟩
  · intro ha
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp ha
    have hp : codeEquiv (r, false) ^ 8 = 1 := by
      rw [← ternaryCodeEquiv_pow, rotation_pow_eight, ternaryCodeEquiv_one]
    have hnonneg : 0 ≤ z % 8 := Int.emod_nonneg z (by decide)
    have hlt : z % 8 < 8 := Int.emod_lt_of_pos z (by decide)
    let i : Fin 8 := ⟨(z % 8).toNat, by omega⟩
    have hi : (i.val : ℤ) = z % 8 := Int.toNat_of_nonneg hnonneg
    apply Finset.mem_image.mpr
    refine ⟨i, Finset.mem_univ _, codeEquiv.injective ?_⟩
    rw [ternaryCodeEquiv_pow, ← zpow_natCast, hi]
    exact (zpow_eq_zpow_emod' z hp).symm.trans hz

set_option maxRecDepth 10000 in
private theorem mem_full_rotation_codes (a : Code) :
    a ∈ ternaryCycleCodes 1 ↔ a.2 = false := by
  revert a
  decide +kernel

/-- A subgroup has a code chart consisting of its rotations and at most one other coset. -/
private theorem exists_ternaryWordCodes_of_subgroup (U : Subgroup ternaryTwoSubgroup) :
    ∃ r : Fin 8, ∃ b : Code, (b.2 = true ∨ b = ternaryCodeOne) ∧
      codeMul b b ∈ ternaryCycleCodes r ∧
      ∀ a : Code, a ∈ ternaryWordCodes r b ↔ codeEquiv a ∈ U := by
  classical
  let R := Subgroup.zpowers (codeEquiv (1, false))
  have hR (a : Code) : codeEquiv a ∈ R ↔ a.2 = false :=
    (mem_ternaryCycleCodes_iff 1 a).symm.trans (mem_full_rotation_codes a)
  let : IsCyclic R := Subgroup.isCyclic_zpowers _
  obtain ⟨g, hg⟩ := (U ⊓ R).isCyclic_iff_exists_zpowers_eq_top.mp
    (Subgroup.isCyclic_of_le inf_le_right)
  obtain ⟨a, rfl⟩ := codeEquiv.surjective g
  have ha : codeEquiv a ∈ U ⊓ R := hg ▸ Subgroup.mem_zpowers (codeEquiv a)
  have hs : a.2 = false := (hR a).mp ha.2
  let r := a.1
  have hr : (r, false) = a := Prod.ext rfl hs.symm
  have hrot (x : Code) : x ∈ ternaryCycleCodes r ↔ codeEquiv x ∈ U ∧ x.2 = false := by
    rw [mem_ternaryCycleCodes_iff, hr, hg, Subgroup.mem_inf, hR]
  have hex : ∃ b : Code, (b.2 = true ∨ b = ternaryCodeOne) ∧ codeEquiv b ∈ U ∧
      ∀ x : Code, codeEquiv x ∈ U → x.2 = true → b.2 = true := by
    by_cases h : ∃ b : Code, codeEquiv b ∈ U ∧ b.2 = true
    · obtain ⟨b, hb, hsign⟩ := h
      exact ⟨b, Or.inl hsign, hb, fun _ _ _ => hsign⟩
    · refine ⟨ternaryCodeOne, Or.inr rfl, ?_, fun x hx hsign => (h ⟨x, hx, hsign⟩).elim⟩
      rw [ternaryCodeEquiv_one]
      exact U.one_mem
  obtain ⟨b, hb, hbU, hbSign⟩ := hex
  refine ⟨r, b, hb, (hrot (codeMul b b)).mpr ⟨?_, ?_⟩, ?_⟩
  · rw [ternaryCodeEquiv_mul]
    exact U.mul_mem hbU hbU
  · simp [codeMul]
  · intro x
    change x ∈ ternaryCycleCodes r ∪ (ternaryCycleCodes r).image (fun a => codeMul a b) ↔ _
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact ((hrot x).mp hx).1
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        rw [ternaryCodeEquiv_mul]
        exact U.mul_mem ((hrot y).mp hy).1 hbU
    · intro hx
      apply Finset.mem_union.mpr
      cases hxSign : x.2
      · exact Or.inl ((hrot x).mpr ⟨hx, hxSign⟩)
      · let y := codeMul x (codeInv b)
        have hbTrue := hbSign x hx hxSign
        right
        refine Finset.mem_image.mpr ⟨y, (hrot y).mpr ⟨?_, ?_⟩, ?_⟩
        · dsimp only [y]
          rw [ternaryCodeEquiv_mul, ternaryCodeEquiv_inv]
          exact U.mul_mem hx (U.inv_mem hbU)
        · simp [y, codeMul, codeInv, hxSign, hbTrue]
        · apply codeEquiv.injective
          dsimp only [y]
          rw [ternaryCodeEquiv_mul, ternaryCodeEquiv_mul, ternaryCodeEquiv_inv,
            mul_assoc, inv_mul_cancel, mul_one]

end Erdos1160
