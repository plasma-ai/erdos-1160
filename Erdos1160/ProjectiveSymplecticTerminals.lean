module

public import Erdos1160.HigherProjectiveOuterBinary
import all Erdos1160.HigherProjectiveOuterBinary
import all Erdos1160.ProjectiveSpecialLinearBinarySquare
public import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.Reindex
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # Projective symplectic terminals over odd finite fields -/

@[expose] public section

open Finset Matrix
open scoped MatrixGroups

namespace Erdos1160

/-- An embedding gives a cardinal inequality after taking central quotients, even when
the center of the subgroup has noncentral image. -/
theorem card_quotient_center_le_of_injective {X Y : Type*} [Group X] [Group Y] [Finite X] [Finite Y]
    (f : X →* Y) (hf : Function.Injective f) : Nat.card (X ⧸ Subgroup.center X) ≤ Nat.card (Y ⧸ Subgroup.center Y) := by
  let u := (QuotientGroup.mk' (Subgroup.center Y)).comp f
  have hker : u.ker ≤ Subgroup.center X := by
    intro x hx
    have hx' : f x ∈ Subgroup.center Y := (QuotientGroup.eq_one_iff (f x)).mp (MonoidHom.mem_ker.mp hx)
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply hf
    simpa only [map_mul] using Subgroup.mem_center_iff.mp hx' (f y)
  let v := QuotientGroup.map u.ker (Subgroup.center X) (MonoidHom.id X) hker
  have hv : Function.Surjective v := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center X) y
    exact ⟨QuotientGroup.mk x, rfl⟩
  exact (Nat.card_le_card_of_surjective v hv).trans (((Nat.card_congr (QuotientGroup.quotientKerEquivRange u).toEquiv).le).trans
    (Nat.card_le_card_of_injective u.range.subtype u.range.subtype_injective))

private def symplecticLevi (r : ℕ) (F : Type) [Field F] :
    GL (Fin r) F →* Matrix.symplecticGroup (Fin r) F where
  toFun A := ⟨Matrix.fromBlocks (A : Matrix _ _ _) 0 0 ((↑(A⁻¹) : Matrix _ _ _)ᵀ), by
    apply SymplecticGroup.fromBlocks_mem_iff.mpr
    simp [← Matrix.transpose_mul]⟩
  map_one' := by apply Subtype.ext; simp [Matrix.fromBlocks_one]
  map_mul' A B := by
    apply Subtype.ext
    simp [Matrix.fromBlocks_multiply, _root_.mul_inv_rev, Matrix.transpose_mul]

private theorem symplecticLevi_injective (r : ℕ) (F : Type) [Field F] : Function.Injective (symplecticLevi r F) := by
  intro A B h
  apply Units.ext
  exact (Matrix.fromBlocks_inj.mp (congrArg Subtype.val h)).1

private def symplecticToGeneralLinear (r : ℕ) (F : Type) [Field F] :
    Matrix.symplecticGroup (Fin r) F →* GL (Fin (r + r)) F :=
  let e := Units.mapEquiv (Matrix.reindexRingEquiv F (finSumFinEquiv (m := r) (n := r))).toMulEquiv
  e.toMonoidHom.comp ((Units.map (Matrix.symplecticGroup (Fin r) F).subtype).comp (toUnits.toMonoidHom))

private theorem symplecticToGeneralLinear_injective (r : ℕ) (F : Type) [Field F] :
    Function.Injective (symplecticToGeneralLinear r F) := by
  intro A B h
  let e := Units.mapEquiv (Matrix.reindexRingEquiv F (finSumFinEquiv (m := r) (n := r))).toMulEquiv
  apply Subtype.ext
  exact congrArg Units.val (e.injective h)

private noncomputable def symplecticProjectiveEquiv (r : ℕ) {F K : Type*} [Field F] [Field K] (e : F ≃+* K) :
    Matrix.symplecticGroup (Fin r) F ⧸ Subgroup.center (Matrix.symplecticGroup (Fin r) F) ≃*
      Matrix.symplecticGroup (Fin r) K ⧸ Subgroup.center (Matrix.symplecticGroup (Fin r) K) := by
  let u : Matrix.symplecticGroup (Fin r) F ≃* Matrix.symplecticGroup (Fin r) K :=
    { toFun := fun A => ⟨A.val.map e, SymplecticGroup.map_mem A.property e⟩
      invFun := fun A => ⟨A.val.map e.symm, SymplecticGroup.map_mem A.property e.symm⟩
      map_mul' := fun A B => Subtype.ext (by simp [Matrix.map_mul])
      left_inv := fun A => by apply Subtype.ext; ext i j; exact e.symm_apply_apply _
      right_inv := fun A => by apply Subtype.ext; ext i j; exact e.apply_symm_apply _ }
  exact QuotientGroup.congr _ _ u (Subgroup.map_center_eq u)

/-- The abstract central quotient of the symplectic group on a rank-2r symplectic space. -/
def IsProjectiveSymplecticModel (r q : ℕ) (D : FiniteGrp.{0}) : Prop :=
  ∃ (F : Type) (field : Field F),
    letI := field
    Nat.card F = q ∧ Nonempty ((Matrix.symplecticGroup (Fin r) F ⧸ Subgroup.center (Matrix.symplecticGroup (Fin r) F)) ≃* D)

private theorem symplecticFieldModel_data {r q : ℕ} (hr : 6 ≤ r) (ho : Odd q)
    {D : FiniteGrp.{0}} (h : IsProjectiveSymplecticModel r q D) :
    r ≤ Nat.card D ∧ q ≤ Nat.card D ∧ BinaryPartAtMostOddSquare (Nat.card D) := by
  classical
  obtain ⟨F, field, hF, ⟨e⟩⟩ := h
  let : Field F := field
  let : Finite F := (Nat.card_pos_iff.mp (show 0 < Nat.card F by have := ho.pos; omega)).2
  let := Fintype.ofFinite F
  let S := Matrix.symplecticGroup (Fin r) F
  have hcardF : Fintype.card F = q := by simpa only [← Nat.card_eq_fintype_card] using hF
  have hGL := card_quotient_center_le_of_injective (symplecticLevi r F) (symplecticLevi_injective r F)
  let π := Matrix.ProjGenLinGroup.mk (n := Fin r) (R := F)
  let : Finite (PGL(r, F)) := Finite.of_surjective π Matrix.ProjGenLinGroup.mk_surjective
  have hPSL := Nat.card_le_card_of_injective (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin r) (R := F))
    Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
  have hSD := (hPSL.trans hGL).trans (Nat.card_congr e.toEquiv).le
  obtain ⟨hdim, hfield⟩ := projectiveSpecialLinear_parameters_le_card r (by omega) F
  refine ⟨hdim.trans hSD, (hF ▸ hfield).trans hSD, ?_⟩
  have hdivG := Subgroup.card_dvd_of_injective (symplecticToGeneralLinear r F) (symplecticToGeneralLinear_injective r F)
  have hdiv : Nat.card D ∣ Nat.card (GL (Fin (r + r)) F) :=
    (Nat.card_congr e.toEquiv) ▸ (Subgroup.center S).card_quotient_dvd_card.trans hdivG
  have hb := Nat.le_of_dvd (Nat.two_pow_pos _) (Nat.ordProj_dvd_ordProj_of_dvd Nat.card_pos.ne' hdiv 2)
  have hl := (projectiveSpecialLinear_order_lower r (by omega) F).trans hSD
  rw [hcardF] at hl
  have hq : 1 < q := hcardF ▸ Fintype.one_lt_card (α := F)
  have hc : (ordProj[2] (Nat.card D)) ^ 3 ≤ Nat.card D ^ 2 := by
    calc
      _ ≤ (ordProj[2] (Nat.card (GL (Fin (r + r)) F))) ^ 3 := Nat.pow_le_pow_left hb _
      _ ≤ (q ^ 5) ^ (r + r) := by rw [Matrix.card_GL_field, hcardF]; exact projective_gl_odd_cube hq ho _
      _ ≤ (q ^ ((r - 1) * r)) ^ 2 := by
        rw [← pow_mul, ← pow_mul]
        apply Nat.pow_le_pow_right hq.le
        have := Nat.mul_le_mul_right r (by omega : 5 ≤ r - 1)
        omega
      _ ≤ _ := Nat.pow_le_pow_left hl _
  change ordProj[2] (Nat.card D) ≤ oddPart (Nat.card D) ^ 2
  apply Nat.le_of_mul_le_mul_left (c := (ordProj[2] (Nat.card D)) ^ 2) _ (pow_pos (Nat.two_pow_pos _) _)
  calc
    _ = (ordProj[2] (Nat.card D)) ^ 3 := by ring
    _ ≤ _ := hc
    _ = _ := by
      conv_lhs => rw [← two_pow_mul_oddPart (Nat.card D)]
      rw [mul_pow]

/-- A fixed field order and symplectic dimension determine the abstract quotient. -/
theorem gWith_projectiveSymplecticModel_le_one (r q d : ℕ) (hq : 0 < q) :
    gWith (IsProjectiveSymplecticModel r q) d ≤ 1 := by
  classical
  apply (Set.ncard_le_one_iff (classesWith_finite _ d)).mpr
  rintro _ _ ⟨G, ⟨_, F, field, hF, ⟨u⟩⟩, rfl⟩ ⟨H, ⟨_, K, field', hK, ⟨v⟩⟩, rfl⟩
  let : Field F := field
  let : Field K := field'
  let : Finite F := (Nat.card_pos_iff.mp (show 0 < Nat.card F by omega)).2
  let : Finite K := (Nat.card_pos_iff.mp (show 0 < Nat.card K by omega)).2
  let := Fintype.ofFinite F
  let := Fintype.ofFinite K
  have hcard : Fintype.card F = Fintype.card K := by simpa only [← Nat.card_eq_fintype_card] using hF.trans hK.symm
  exact (cls_eq_iff G H).mpr ⟨(u.symm.trans (symplecticProjectiveEquiv r (FiniteField.ringEquivOfCardEq hcard))).trans v⟩

/-- The projective symplectic groups on at least six hyperbolic pairs over odd finite fields. -/
def IsHighRankOddProjectiveSymplecticType (D : FiniteGrp.{0}) : Prop :=
  ∃ r q, 6 ≤ r ∧ Odd q ∧ IsProjectiveSymplecticModel r q D

theorem isHighRankOddProjectiveSymplecticType_mulEquiv_iff (D E : FiniteGrp.{0}) (e : D ≃* E) :
    IsHighRankOddProjectiveSymplecticType D ↔ IsHighRankOddProjectiveSymplecticType E := by
  constructor
  · rintro ⟨r, q, hr, hq, F, field, hF, ⟨u⟩⟩
    exact ⟨r, q, hr, hq, F, field, hF, ⟨u.trans e⟩⟩
  · rintro ⟨r, q, hr, hq, F, field, hF, ⟨u⟩⟩
    exact ⟨r, q, hr, hq, F, field, hF, ⟨u.trans e.symm⟩⟩

theorem binaryPartAtMostOddSquare_highRankOddProjectiveSymplectic {D : FiniteGrp.{0}}
    (h : IsHighRankOddProjectiveSymplecticType D) : BinaryPartAtMostOddSquare (Nat.card D) := by
  obtain ⟨r, q, hr, hq, hm⟩ := h
  exact (symplecticFieldModel_data hr hq hm).2.2

theorem gWith_highRankOddProjectiveSymplecticType_le_sq (d : ℕ) : gWith IsHighRankOddProjectiveSymplecticType d ≤ d ^ 2 := by
  classical
  let P (i : Fin d × Fin d) := IsProjectiveSymplecticModel (i.1.val + 1) (i.2.val + 1)
  calc
    _ ≤ ∑ i, gWith (P i) d := by
      apply Higman.gWith_le_sum_of_order_cover
      rintro D hD ⟨r, q, hr, ho, h⟩
      obtain ⟨hd1, hd2, _⟩ := symplecticFieldModel_data hr ho h
      let i : Fin d × Fin d := (⟨r - 1, by omega⟩, ⟨q - 1, by have := ho.pos; omega⟩)
      refine ⟨i, ?_⟩
      change IsProjectiveSymplecticModel (r - 1 + 1) (q - 1 + 1) D
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r), Nat.sub_add_cancel ho.pos] using h
    _ ≤ ∑ _ : Fin d × Fin d, 1 := sum_le_sum fun i _ => gWith_projectiveSymplecticModel_le_one _ _ _ (Nat.succ_pos _)
    _ = _ := by simp [pow_two]

end Erdos1160
