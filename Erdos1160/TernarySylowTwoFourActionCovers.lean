module

public import Erdos1160.TernarySylowTwoMatrices
import all Erdos1160.TernarySylowTwoMatrices
import all Erdos1160.TernarySylowTwoWords
import all Erdos1160.TernarySylowTwoSubgroupCharts
import all Erdos1160.TernarySylowTwoFourActionCertificate

/-!
# Cyclic and Klein four action covers for the ternary plane

Lift the checked code representatives into each subgroup. Cyclic generator
inversion and the six changes of Klein generators are allowed in the covers.
-/

@[expose] public section

open scoped MatrixGroups

namespace Erdos1160

local instance ternarySylowTwoFourActionCoversPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance ternarySylowTwoFourActionCoversPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private theorem codeEquiv_conjugate (u a : Code) :
    codeEquiv (conjugateCode u a) = codeEquiv u * codeEquiv a * (codeEquiv u)⁻¹ := by
  simp only [conjugateCode, ternaryCodeEquiv_mul, ternaryCodeEquiv_inv]

private theorem ternarySubgroupFourActionCovers (U : Subgroup ternaryTwoSubgroup) :
    (∃ X : Finset U, X.card ≤ 5 ∧ ∀ a : U, a ^ 4 = 1 →
      ∃ b ∈ X, ∃ u : U, u * a * u⁻¹ = b ∨ u * a⁻¹ * u⁻¹ = b) ∧
    (∃ Y : Finset (U × U), Y.card ≤ 6 ∧ ∀ a b : U, a ^ 2 = 1 → b ^ 2 = 1 → Commute a b →
      ∃ v ∈ Y, ∃ u : U, ∃ i j : Fin 3, i ≠ j ∧
        (u * ![a, b, a * b] i * u⁻¹, u * ![a, b, a * b] j * u⁻¹) = v) := by
  classical
  obtain ⟨r, s, hs, hss, hchart⟩ := exists_ternaryWordCodes_of_subgroup U
  obtain ⟨d, hd⟩ := subgroupCode_chart r s hs hss
  rw [hd] at hchart
  let decode (a : subgroupCodes d) : U := ⟨codeEquiv a.val, (hchart a.val).mp a.property⟩
  let encode (a : U) : subgroupCodes d :=
    ⟨codeEquiv.symm a.val, (hchart _).mpr ((codeEquiv.apply_symm_apply a.val).symm ▸ a.property)⟩
  have hCode (a : U) : codeEquiv (encode a).val = a.val := codeEquiv.apply_symm_apply a.val
  have hroot (a : U) (n : ℕ) (ha : a ^ n = 1) :
      ternaryCodePow (encode a).val n = ternaryCodeOne := by
    apply codeEquiv.injective
    rw [ternaryCodeEquiv_pow, hCode, ternaryCodeEquiv_one]
    exact congrArg Subtype.val ha
  constructor
  · obtain ⟨hcard, hsubset⟩ := cyclicCodeReps_data d
    let rep (a : cyclicCodeReps d) : U := decode ⟨a.val, hsubset a.property⟩
    refine ⟨Finset.univ.image rep, Finset.card_image_le.trans ?_, ?_⟩
    · simpa only [Finset.card_univ, Fintype.card_coe] using hcard
    · intro a ha
      obtain ⟨b, u, hb⟩ := cyclicCodeReps_cover d (encode a) (hroot a 4 ha)
      refine ⟨rep b, Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩, decode u, ?_⟩
      rcases hb with h | h
      · left
        apply Subtype.ext
        change codeEquiv u.val * a.val * (codeEquiv u.val)⁻¹ = codeEquiv b.val
        simpa only [codeEquiv_conjugate, hCode] using congrArg codeEquiv h
      · right
        apply Subtype.ext
        change codeEquiv u.val * a.val⁻¹ * (codeEquiv u.val)⁻¹ = codeEquiv b.val
        simpa only [codeEquiv_conjugate, ternaryCodeEquiv_inv, hCode] using congrArg codeEquiv h
  · obtain ⟨hcard, hsubset⟩ := kleinCodeReps_data d
    let rep (p : kleinCodeReps d) : U × U :=
      (decode ⟨p.val.1, (hsubset p).1⟩, decode ⟨p.val.2, (hsubset p).2⟩)
    refine ⟨Finset.univ.image rep, Finset.card_image_le.trans ?_, ?_⟩
    · simpa only [Finset.card_univ, Fintype.card_coe] using hcard
    · intro a b ha hb hc
      have hcomm : codeMul (encode a).val (encode b).val = codeMul (encode b).val (encode a).val := by
        apply codeEquiv.injective
        simp only [ternaryCodeEquiv_mul, hCode]
        exact congrArg Subtype.val hc.eq
      have hEntry (i : Fin 3) :
          codeEquiv (kleinCodeEntry (encode a).val (encode b).val i) =
            ((![a, b, a * b] : Fin 3 → U) i).val := by
        fin_cases i
        · exact hCode a
        · exact hCode b
        · change codeEquiv (codeMul (encode a).val (encode b).val) = a.val * b.val
          simp only [ternaryCodeEquiv_mul, hCode]
      obtain ⟨v, u, i, j, hij, h⟩ :=
        kleinCodeReps_cover d (encode a) (encode b) (hroot a 2 ha) (hroot b 2 hb) hcomm
      refine ⟨rep v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩, decode u, i, j, hij, ?_⟩
      apply Prod.ext <;> apply Subtype.ext
      · change codeEquiv u.val * ((![a, b, a * b] : Fin 3 → U) i).val * (codeEquiv u.val)⁻¹ =
          codeEquiv v.val.1
        simpa only [codeEquiv_conjugate, hEntry] using congrArg (fun p : Code × Code => codeEquiv p.1) h
      · change codeEquiv u.val * ((![a, b, a * b] : Fin 3 → U) j).val * (codeEquiv u.val)⁻¹ =
          codeEquiv v.val.2
        simpa only [codeEquiv_conjugate, hEntry] using congrArg (fun p : Code × Code => codeEquiv p.2) h

/-- Within each subgroup of a fixed ternary Sylow two subgroup, cyclic-four and
Klein-four generator images have covers of size five and six, respectively. -/
theorem exists_sylow_two_ternary_plane_subgroup_four_action_covers :
    ∃ T : Sylow 2 (GL (Fin 2) (ZMod 3)), ∀ U : Subgroup T,
      (∃ X : Finset U, X.card ≤ 5 ∧ ∀ a : U, a ^ 4 = 1 →
        ∃ b ∈ X, ∃ u : U, u * a * u⁻¹ = b ∨ u * a⁻¹ * u⁻¹ = b) ∧
      (∃ Y : Finset (U × U), Y.card ≤ 6 ∧ ∀ a b : U, a ^ 2 = 1 → b ^ 2 = 1 → Commute a b →
        ∃ v ∈ Y, ∃ u : U, ∃ i j : Fin 3, i ≠ j ∧
          (u * ![a, b, a * b] i * u⁻¹, u * ![a, b, a * b] j * u⁻¹) = v) := by
  have hp : IsPGroup 2 ternaryTwoSubgroup := IsPGroup.of_card (n := 4) card_ternaryTwoSubgroup
  have hL : Nat.card (GL (Fin 2) (ZMod 3)) = 48 :=
    (Matrix.card_GL_field (𝔽 := ZMod 3) 2).trans (by decide +kernel)
  have hindex : ternaryTwoSubgroup.index = 3 := by
    have h := ternaryTwoSubgroup.card_mul_index
    rw [card_ternaryTwoSubgroup, hL] at h
    omega
  exact ⟨hp.toSylow (by rw [hindex]; decide), ternarySubgroupFourActionCovers⟩

/--
info: 'Erdos1160.exists_sylow_two_ternary_plane_subgroup_four_action_covers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_sylow_two_ternary_plane_subgroup_four_action_covers

end Erdos1160
