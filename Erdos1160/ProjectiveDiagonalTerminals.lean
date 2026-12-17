module

public import Erdos1160.HigherProjectiveSpecialLinearTail
import all Erdos1160.ProjectiveSpecialLinearBinarySquare
import all Erdos1160.HighSocleExcessTail
import all Erdos1160.ChiefFactorLogBound
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # All subgroups between the projective special and general linear groups -/

@[expose] public section

open Finset
open scoped MatrixGroups

namespace Erdos1160

private theorem projective_diagonal_subgroup_eq_of_card {r : ℕ} (hr : 0 < r)
    (F : Type) [Field F] [Finite F] (H K : Subgroup (PGL(r, F)))
    (hH : (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin r) (R := F)).range ≤ H)
    (hK : (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin r) (R := F)).range ≤ K)
    (hcard : Nat.card H = Nat.card K) : H = K := by
  classical
  let : NeZero r := ⟨hr.ne'⟩
  let π := Matrix.ProjGenLinGroup.mk (n := Fin r) (R := F)
  let δ := Matrix.GeneralLinearGroup.det (n := Fin r) (R := F)
  have hπ : Function.Surjective π := Matrix.ProjGenLinGroup.mk_surjective
  let : Finite (PGL(r, F)) := Finite.of_surjective π hπ
  have hδ : Function.Surjective δ := Matrix.GeneralLinearGroup.det_surjective
  have hker (T : Subgroup (PGL(r, F))) (hT : (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin r) (R := F)).range ≤ T) :
      δ.ker ≤ T.comap π := by
    change Matrix.GeneralLinearGroup.det.ker ≤ T.comap π
    rw [← Matrix.SpecialLinearGroup.range_toGL_eq_ker_det]
    rintro _ ⟨a, rfl⟩
    exact hT ⟨QuotientGroup.mk a, rfl⟩
  have hI : H.index = K.index := by rw [H.index_eq_card_div, K.index_eq_card_div, hcard]
  have hind (T : Subgroup (PGL(r, F))) (hT : δ.ker ≤ T.comap π) :
      ((T.comap π).map δ).index = T.index := by
    rw [← ((T.comap π).map δ).index_comap_of_surjective hδ,
      Subgroup.comap_map_eq_self hT, T.index_comap_of_surjective hπ]
  have hsame : (H.comap π).map δ = (K.comap π).map δ := by
    have hidx := (hind H (hker H hH)).trans (hI.trans (hind K (hker K hK)).symm)
    exact le_antisymm (IsCyclic.subgroup_le_iff_index_dvd.mpr (hidx ▸ dvd_refl _))
      (IsCyclic.subgroup_le_iff_index_dvd.mpr (hidx.symm ▸ dvd_refl _))
  have he := congrArg (fun T : Subgroup Fˣ => T.comap δ) hsame
  simp only [Subgroup.comap_map_eq_self (hker H hH), Subgroup.comap_map_eq_self (hker K hK)] at he
  have he' := congrArg (fun T : Subgroup (GL (Fin r) F) => T.map π) he
  simpa only [Subgroup.map_comap_eq_self_of_surjective hπ] using he'

private noncomputable def projectiveGeneralLinearEquivOfFieldEquiv (r : ℕ)
    {F K : Type*} [Field F] [Field K] (e : F ≃+* K) : PGL(r, F) ≃* PGL(r, K) :=
  { Matrix.ProjGenLinGroup.map e.toRingHom with
    invFun := Matrix.ProjGenLinGroup.map e.symm.toRingHom
    left_inv := fun g => by
      change ((Matrix.ProjGenLinGroup.map e.symm.toRingHom).comp (Matrix.ProjGenLinGroup.map e.toRingHom)) g = g
      rw [← Matrix.ProjGenLinGroup.map_comp, e.symm_toRingHom_comp_toRingHom, Matrix.ProjGenLinGroup.map_id]
      rfl
    right_inv := fun g => by
      change ((Matrix.ProjGenLinGroup.map e.toRingHom).comp (Matrix.ProjGenLinGroup.map e.symm.toRingHom)) g = g
      rw [← Matrix.ProjGenLinGroup.map_comp, e.toRingHom_comp_symm_toRingHom, Matrix.ProjGenLinGroup.map_id]
      rfl }

private theorem projective_diagonal_range_le_map {r : ℕ} {F K : Type*} [Field F] [Field K] (e : F ≃+* K)
    (H : Subgroup (PGL(r, F))) (hH : (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin r) (R := F)).range ≤ H) :
    (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin r) (R := K)).range ≤
      H.map (projectiveGeneralLinearEquivOfFieldEquiv r e).toMonoidHom := by
  rintro _ ⟨g, rfl⟩
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center SL(r, K)) g
  let b : SL(r, F) := Matrix.SpecialLinearGroup.map e.symm.toRingHom a
  refine ⟨Matrix.SpecialLinearGroup.toPGL b, hH ⟨QuotientGroup.mk b, rfl⟩, ?_⟩
  change Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map e.toRingHom (Matrix.SpecialLinearGroup.toGL b)) =
    Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL a)
  congr 1
  apply Units.ext
  ext i j
  exact e.apply_symm_apply (a i j)

/-- An actual subgroup of PGL containing the image of PSL. -/
def IsProjectiveDiagonalModel (r q : ℕ) (D : FiniteGrp.{0}) : Prop :=
  ∃ (F : Type) (f : Field F),
    letI := f
    Nat.card F = q ∧ ∃ H : Subgroup (PGL(r, F)),
      (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin r) (R := F)).range ≤ H ∧ Nonempty (H ≃* D)

theorem gWith_projectiveDiagonalModel_le_one {r q : ℕ} (hr : 0 < r) (hq : 0 < q) (d : ℕ) :
    gWith (IsProjectiveDiagonalModel r q) d ≤ 1 := by
  classical
  apply (Set.ncard_le_one_iff (classesWith_finite _ d)).mpr
  rintro _ _ ⟨D, ⟨hD, F, field, hF, H, hH, ⟨u⟩⟩, rfl⟩ ⟨E, ⟨hE, K, field', hK, L, hL, ⟨v⟩⟩, rfl⟩
  let : Field F := field
  let : Field K := field'
  let : Finite F := (Nat.card_pos_iff.mp (show 0 < Nat.card F by omega)).2
  let : Finite K := (Nat.card_pos_iff.mp (show 0 < Nat.card K by omega)).2
  let := Fintype.ofFinite F
  let := Fintype.ofFinite K
  let e := FiniteField.ringEquivOfCardEq (by simpa only [← Nat.card_eq_fintype_card] using hF.trans hK.symm)
  let w := (projectiveGeneralLinearEquivOfFieldEquiv r e).subgroupMap H
  have hw := projective_diagonal_subgroup_eq_of_card hr K _ L (projective_diagonal_range_le_map e H hH) hL
    ((Nat.card_congr w.toEquiv).symm.trans ((Nat.card_congr u.toEquiv).trans (hD.trans (hE.symm.trans (Nat.card_congr v.toEquiv).symm))))
  exact (cls_eq_iff D E).mpr ⟨((u.symm.trans w).trans (MulEquiv.subgroupCongr hw)).trans v⟩

private theorem projectiveDiagonalModel_data {r q : ℕ} {D : FiniteGrp.{0}} (hr : 3 ≤ r) (hq : 0 < q)
    (h : IsProjectiveDiagonalModel r q D) : r ≤ Nat.card D ∧ q ≤ Nat.card D ∧ BinaryPartAtMostOddSquare (Nat.card D) := by
  obtain ⟨F, field, hF, H, hH, ⟨u⟩⟩ := h
  let : Field F := field
  let : Finite F := (Nat.card_pos_iff.mp (show 0 < Nat.card F by omega)).2
  let π := Matrix.ProjGenLinGroup.mk (n := Fin r) (R := F)
  let : Finite (PGL(r, F)) := Finite.of_surjective π Matrix.ProjGenLinGroup.mk_surjective
  let j := (Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin r) (R := F)).codRestrict H fun x => hH ⟨x, rfl⟩
  have hj : Function.Injective j := fun _ _ hxy => Matrix.ProjectiveSpecialLinearGroup.toPGL_injective (congrArg Subtype.val hxy)
  have hs := (Nat.card_le_card_of_injective j hj).trans_eq (Nat.card_congr u.toEquiv)
  have hd : Nat.card D ∣ Nat.card (Matrix.GeneralLinearGroup (Fin r) F) := by
    rw [← Nat.card_congr u.toEquiv]
    exact H.card_subgroup_dvd_card.trans (Subgroup.center (GL (Fin r) F)).card_quotient_dvd_card
  obtain ⟨h1, h2⟩ := projectiveSpecialLinear_parameters_le_card r (by omega) F
  rw [hF] at h2
  exact ⟨h1.trans hs, h2.trans hs, binaryPartAtMostOddSquare_of_projectiveLinearOrder r hr F hd hs⟩

/-- All intermediate projective subgroups of all dimensions at least three. -/
def IsHigherProjectiveDiagonalType (D : FiniteGrp.{0}) : Prop :=
  ∃ r q, 3 ≤ r ∧ 0 < q ∧ IsProjectiveDiagonalModel r q D

theorem isHigherProjectiveDiagonalType_mulEquiv_iff (D E : FiniteGrp.{0}) (e : D ≃* E) :
    IsHigherProjectiveDiagonalType D ↔ IsHigherProjectiveDiagonalType E := by
  constructor
  · rintro ⟨r, q, hr, hq, F, field, hF, H, hH, ⟨u⟩⟩
    exact ⟨r, q, hr, hq, F, field, hF, H, hH, ⟨u.trans e⟩⟩
  · rintro ⟨r, q, hr, hq, F, field, hF, H, hH, ⟨u⟩⟩
    exact ⟨r, q, hr, hq, F, field, hF, H, hH, ⟨u.trans e.symm⟩⟩

/-- At fixed terminal order, all field sizes and dimensions together contribute at most d squared classes. -/
theorem gWith_higherProjectiveDiagonalType_le_sq (d : ℕ) : gWith IsHigherProjectiveDiagonalType d ≤ d ^ 2 := by
  classical
  let A (i : Fin d × Fin d) := IsProjectiveDiagonalModel (i.1.val + 1) (i.2.val + 1)
  calc
    _ ≤ ∑ i, gWith (A i) d := by
      apply Higman.gWith_le_sum_of_order_cover
      rintro D hD ⟨r, q, hr, hq, hm⟩
      obtain ⟨h1, h2, _⟩ := projectiveDiagonalModel_data hr hq hm
      let i : Fin d × Fin d := (⟨r - 1, by omega⟩, ⟨q - 1, by omega⟩)
      refine ⟨i, ?_⟩
      change IsProjectiveDiagonalModel (r - 1 + 1) (q - 1 + 1) D
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ r), Nat.sub_add_cancel hq] using hm
    _ ≤ ∑ _ : Fin d × Fin d, 1 := sum_le_sum fun i _ => gWith_projectiveDiagonalModel_le_one (Nat.succ_pos _) (Nat.succ_pos _) _
    _ = _ := by simp [pow_two]

private theorem higherProjectiveDiagonal_root_le (d : ℕ) (hd : 0 < d) :
    gWith (fun D => solvableRadical D = ⊥ ∧ IsHigherProjectiveDiagonalType D) d ≤ chiefFactorEnvelope d := by
  apply (Higman.gWith_le_of_order_cover (Q := IsHigherProjectiveDiagonalType) fun _ _ h => h.2).trans
  apply (gWith_higherProjectiveDiagonalType_le_sq d).trans
  by_cases h : d = 1
  · subst d
    simpa only [one_pow] using (show 1 ≤ chiefFactorEnvelope 1 by have := chiefFactorEnvelope_pos (by decide : 0 < 1); omega)
  have hlen : 0 < d.primeFactorsList.length := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil d).mpr (by omega))
  exact (Nat.pow_le_pow_right hd (by omega : 2 ≤ 2 * d.primeFactorsList.length)).trans
    (Nat.le_mul_of_pos_right _ (chiefFactorWeight_pos d))

theorem gWith_higherProjectiveDiagonal_radical_quotient_le (n : ℕ) (hn : 0 < n) :
    gWith (HasSolvableRadicalQuotientIn IsHigherProjectiveDiagonalType) n ≤ n * chiefFactorEnvelope n := by
  simpa only [pow_zero, one_mul] using gWith_radical_quotient_le_with_terminal_excess _
    isHigherProjectiveDiagonalType_mulEquiv_iff 0
    (fun d hd => by simpa only [pow_zero, one_mul] using higherProjectiveDiagonal_root_le d hd) n hn

/-- Arbitrary solvable radicals over every intermediate projective group fit the high-row budget. -/
theorem mul_sum_high_higherProjectiveDiagonal_radical_quotients_le {M C L m : ℕ}
    (hpower : PowerUpperBound M C) (hM : M ≤ max 417 (5 * m / 7 + 2)) (hbudget : L * C ≤ 2 ^ m) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (HasSolvableRadicalQuotientIn IsHigherProjectiveDiagonalType) n) ≤ g (2 ^ m) := by
  refine le_trans (Nat.mul_le_mul_left L (sum_le_sum ?_))
    (mul_sum_high_socle_excess_le (fun _ => IsHigherProjectiveDiagonalType)
      (fun _ => isHigherProjectiveDiagonalType_mulEquiv_iff)
      (fun b d hd => (higherProjectiveDiagonal_root_le d hd).trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos b)))
      hpower hM hbudget)
  intro n _
  apply Higman.gWith_le_of_order_cover
  intro G hG h
  refine ⟨?_, h⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  let : Group.IsNilpotent P.normalCore := (P.isPGroup'.to_le P.normalCore_le).isNilpotent
  apply hasSmallBinaryCoreQuotientAt_of_radical_quotient (hG ▸ Nat.card_pos) hG P
  rw [Nat.card_congr (quotientSolvableRadicalEquiv P.normalCore).toEquiv]
  obtain ⟨r, q, hr, hq, hm⟩ := h
  exact (projectiveDiagonalModel_data hr hq hm).2.2

/-- The same actual diagonal family fits the complete binary-light range. -/
theorem mul_sum_binary_light_higherProjectiveDiagonal_radical_quotients_le {m : ℕ} (hm : 256 ≤ m) :
    64 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n ∧ 7 * n.factorization 2 ≤ 5 * m,
      gWith (HasSolvableRadicalQuotientIn IsHigherProjectiveDiagonalType) n) ≤ g (2 ^ m) :=
  mul_sum_binary_light_le_of_chiefFactorEnvelope_wide hm _ fun n hn _ _ _ =>
    gWith_higherProjectiveDiagonal_radical_quotient_le n hn

end Erdos1160
