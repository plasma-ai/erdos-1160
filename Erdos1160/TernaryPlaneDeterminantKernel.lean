module

public import Erdos1160.TernaryPlaneCore
import Mathlib.FieldTheory.Finite.Basic

/-!
# The determinant kernel in the order 432 ternary plane case
-/

@[expose] public section

namespace Erdos1160

variable {Q : Type*} [Group Q] [Finite Q]

local instance ternaryPlaneDeterminantPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The solvable binary-core-free case of order `432` with nonnormal Sylow
three has a normal subgroup of order `216` and index two. -/
theorem exists_normal_index_two_of_nonnormal_sylow_three_of_card_four_hundred_thirty_two
    [Group.IsSolvable Q] (S : Sylow 3 Q) (hQ : Nat.card Q = 432)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥)
    (hS : ¬ S.toSubgroup.Normal) :
    ∃ K : Subgroup Q, K.Normal ∧ K.index = 2 ∧ Nat.card K = 216 := by
  obtain ⟨_, _, _, hcard, _, _, f, hf⟩ :=
    ternary_plane_core_of_solvable_odd_twenty_seven_of_nonnormal_sylow_three
      (u := 4) S hQ hcore hS
  have hGL : Nat.card (Matrix.GeneralLinearGroup (Fin 2) (ZMod 3)) = 2 ^ 4 * 3 := by
    rw [Matrix.card_GL_field (𝔽 := ZMod 3), ZMod.card, Fin.prod_univ_two]
    decide +kernel
  have hf_surj : Function.Surjective f :=
    ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf, hcard.trans hGL.symm⟩).surjective
  let d : Matrix.GeneralLinearGroup (Fin 2) (ZMod 3) →* (ZMod 3)ˣ :=
    Matrix.GeneralLinearGroup.det
  let χ := d.comp (f.comp (QuotientGroup.mk' S.normalCore))
  have hχ : Function.Surjective χ := Matrix.GeneralLinearGroup.det_surjective.comp
    (hf_surj.comp (QuotientGroup.mk'_surjective S.normalCore))
  have hindex : χ.ker.index = 2 := by
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hχ, Subgroup.card_top,
      Nat.card_eq_fintype_card, ZMod.card_units]
  have hK := χ.ker.card_mul_index
  rw [hindex, hQ] at hK
  exact ⟨χ.ker, inferInstance, hindex, by omega⟩

end Erdos1160

/-- info: 'Erdos1160.exists_normal_index_two_of_nonnormal_sylow_three_of_card_four_hundred_thirty_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_normal_index_two_of_nonnormal_sylow_three_of_card_four_hundred_thirty_two
