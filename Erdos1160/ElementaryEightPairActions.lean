module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Equiv
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Pairs of actions on the elementary abelian group of order eight

Column coordinates reduce the simultaneous conjugacy problem to finite
checks. The second automorphism is normalized first. Its identity case
has two representatives, and its nonidentity case has three.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private abbrev F := ZMod 2
private abbrev Vec := F × F × F
private abbrev Cols := Vec × Vec × Vec
private abbrev CoordGroup := Multiplicative Vec

private def basisVector : Fin 3 → Vec := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)]

private def applyColumns (c : Cols) (x : Vec) : Vec :=
  x.1 • c.1 + x.2.1 • c.2.1 + x.2.2 • c.2.2

private def columnProduct (a b : Cols) : Cols :=
  (applyColumns a b.1, applyColumns a b.2.1, applyColumns a b.2.2)

private def identityColumns : Cols := (basisVector 0, basisVector 1, basisVector 2)

private def involutionColumns : Cols := ((1, 0, 0), (0, 1, 0), (1, 0, 1))

private def rotationColumns : Cols := ((0, 1, 0), (1, 1, 0), (0, 0, 1))

private def Nondegenerate (c : Cols) : Prop := ∀ x : Vec, applyColumns c x = 0 → x = 0

private instance (c : Cols) : Decidable (Nondegenerate c) := by
  unfold Nondegenerate
  infer_instance

private def rotationBasis (b : Cols) (i j : Fin 3) : Cols :=
  let u := applyColumns b (basisVector i)
  let v := u + applyColumns b u
  let w := basisVector j
  (v, applyColumns b v, w + applyColumns b w + applyColumns b (applyColumns b w))

private def involutionBasis (a : Cols) (i : Fin 3) (w : Vec) : Cols :=
  let v := basisVector i
  (applyColumns a v + v, w, v)

private def rotatedAlpha : Fin 3 → Cols :=
  ![((1, 0, 0), (1, 1, 0), (0, 0, 1)),
    ((1, 0, 0), (1, 1, 0), (1, 0, 1)),
    ((1, 0, 0), (1, 1, 1), (0, 0, 1))]

private def rotationCentralizer : Fin 3 → Cols :=
  ![identityColumns, rotationColumns, columnProduct rotationColumns rotationColumns]

private def IsRotation (b : Cols) : Prop := columnProduct (columnProduct b b) b = identityColumns

private instance (b : Cols) : Decidable (IsRotation b) := by
  unfold IsRotation
  infer_instance

private def IsInvolution (a : Cols) : Prop := columnProduct a a = identityColumns

private instance (a : Cols) : Decidable (IsInvolution a) := by
  unfold IsInvolution
  infer_instance

private def IsFourthPowerOne (a : Cols) : Prop :=
  let a2 := columnProduct a a
  columnProduct a2 a2 = identityColumns

private instance (a : Cols) : Decidable (IsFourthPowerOne a) := by
  unfold IsFourthPowerOne
  infer_instance

set_option maxRecDepth 8192 in
private theorem rotation_certificate :
    ∀ b : Cols, IsRotation b →
      b = identityColumns ∨ ∃ i : Fin 3, ∃ j : Fin 3,
        Nondegenerate (rotationBasis b i j) ∧
          columnProduct b (rotationBasis b i j) = columnProduct (rotationBasis b i j) rotationColumns := by
  decide +kernel

private def InvolutionWitness (a : Cols) (i : Fin 3) (w : Vec) : Prop :=
  Nondegenerate (involutionBasis a i w) ∧
    columnProduct a (involutionBasis a i w) =
      columnProduct (involutionBasis a i w) involutionColumns

private instance (a : Cols) (i : Fin 3) (w : Vec) : Decidable (InvolutionWitness a i w) := by
  unfold InvolutionWitness
  infer_instance

private def RotatedInvolutionWitness (a : Cols) (i j : Fin 3) : Prop :=
  columnProduct a (rotationCentralizer j) = columnProduct (rotationCentralizer j) (rotatedAlpha i)

private instance (a : Cols) (i j : Fin 3) : Decidable (RotatedInvolutionWitness a i j) := by
  unfold RotatedInvolutionWitness
  infer_instance

set_option maxRecDepth 8192 in
private theorem involution_certificate :
    ∀ a : Cols, IsInvolution a →
      a = identityColumns ∨ ∃ i : Fin 3, ∃ w : Vec, InvolutionWitness a i w := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem rotated_involution_certificate :
    ∀ a : Cols, IsInvolution a →
      IsFourthPowerOne (columnProduct a rotationColumns) →
      ∃ i : Fin 3, ∃ j : Fin 3, RotatedInvolutionWitness a i j := by
  decide +kernel

private theorem rotation_centralizer_certificate :
    ∀ j : Fin 3, Nondegenerate (rotationCentralizer j) ∧
      columnProduct rotationColumns (rotationCentralizer j) =
        columnProduct (rotationCentralizer j) rotationColumns := by
  decide +kernel

private def columns (a : MulAut CoordGroup) : Cols :=
  ((a (Multiplicative.ofAdd (basisVector 0))).toAdd,
    (a (Multiplicative.ofAdd (basisVector 1))).toAdd,
    (a (Multiplicative.ofAdd (basisVector 2))).toAdd)

private theorem apply_columns (a : MulAut CoordGroup) (v : Vec) :
    applyColumns (columns a) v = (a (Multiplicative.ofAdd v)).toAdd := by
  let add : Vec →+ Vec := a.toAdditive.toAddMonoidHom
  let f : Vec →ₗ[F] Vec := add.toZModLinearMap 2
  have hv : v.1 • basisVector 0 + v.2.1 • basisVector 1 + v.2.2 • basisVector 2 = v := by
    ext <;> simp [basisVector]
  change v.1 • f (basisVector 0) + v.2.1 • f (basisVector 1) + v.2.2 • f (basisVector 2) = f v
  rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, hv]

private theorem columns_injective : Function.Injective columns := by
  intro a b h
  apply MulEquiv.ext
  intro x
  apply Multiplicative.toAdd.injective
  exact (apply_columns a x.toAdd).symm.trans
    ((congrArg (fun c => applyColumns c x.toAdd) h).trans (apply_columns b x.toAdd))

private theorem columns_one : columns (1 : MulAut CoordGroup) = identityColumns := rfl

private theorem columns_mul (a b : MulAut CoordGroup) :
    columns (a * b) = columnProduct (columns a) (columns b) := by
  unfold columnProduct
  rw [apply_columns, apply_columns, apply_columns]
  rfl

private def columnsLinearMap (c : Cols) : Vec →ₗ[F] Vec where
  toFun := applyColumns c
  map_add' x y := by
    change (x.1 + y.1) • c.1 + (x.2.1 + y.2.1) • c.2.1 + (x.2.2 + y.2.2) • c.2.2 = _
    dsimp only [applyColumns]
    simp only [add_smul]
    abel
  map_smul' r x := by
    change (r * x.1) • c.1 + (r * x.2.1) • c.2.1 + (r * x.2.2) • c.2.2 = _
    simp only [applyColumns, mul_smul, smul_add, RingHom.id_apply]

private noncomputable def columnsAut (c : Cols) (hc : Nondegenerate c) : MulAut CoordGroup :=
  (LinearEquiv.ofBijective (columnsLinearMap c) (Finite.injective_iff_bijective.mp
    (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hc)))).toAddEquiv.toMultiplicative

private theorem columns_columnsAut (c : Cols) (hc : Nondegenerate c) :
    columns (columnsAut c hc) = c := by
  change (applyColumns c (basisVector 0), applyColumns c (basisVector 1), applyColumns c (basisVector 2)) = c
  simp [applyColumns, basisVector]

private noncomputable def firstInvolution : MulAut CoordGroup :=
  columnsAut involutionColumns (by decide +kernel)

private noncomputable def fixedRotation : MulAut CoordGroup :=
  columnsAut rotationColumns (by decide +kernel)

private noncomputable def rotatedAlphaAut (i : Fin 3) : MulAut CoordGroup :=
  columnsAut (rotatedAlpha i) ((by decide +kernel : ∀ j : Fin 3, Nondegenerate (rotatedAlpha j)) i)

private theorem conj_of_columns {a b : MulAut CoordGroup} {c : Cols} (hc : Nondegenerate c)
    (h : columnProduct (columns a) c = columnProduct c (columns b)) :
    MulAut.conj (columnsAut c hc)⁻¹ a = b := by
  have hm : a * columnsAut c hc = columnsAut c hc * b := columns_injective (by
    simpa only [columns_mul, columns_columnsAut] using h)
  rw [MulAut.conj_apply, inv_inv, mul_assoc, hm, inv_mul_cancel_left]

private theorem columns_square (a : MulAut CoordGroup) (h : a ^ 2 = 1) :
    columnProduct (columns a) (columns a) = identityColumns := by
  simpa only [pow_two, columns_mul, columns_one] using congrArg columns h

private theorem normalize_rotation (b : MulAut CoordGroup) (hb : b ^ 3 = 1) :
    b = 1 ∨ ∃ d : MulAut CoordGroup, MulAut.conj d b = fixedRotation := by
  have hb' : columnProduct (columnProduct (columns b) (columns b)) (columns b) = identityColumns := by
    simpa only [pow_succ, pow_zero, one_mul, columns_mul, columns_one] using congrArg columns hb
  rcases rotation_certificate (columns b) hb' with hid | ⟨i, j, hE, he⟩
  · exact Or.inl (columns_injective (hid.trans columns_one.symm))
  · exact Or.inr ⟨(columnsAut _ hE)⁻¹, conj_of_columns hE
      (by simpa only [fixedRotation, columns_columnsAut] using he)⟩

private theorem normalize_involution (a : MulAut CoordGroup) (ha : a ^ 2 = 1) :
    a = 1 ∨ ∃ d : MulAut CoordGroup, MulAut.conj d a = firstInvolution := by
  rcases involution_certificate (columns a) (columns_square a ha) with hid | ⟨i, w, hw⟩
  · exact Or.inl (columns_injective (hid.trans columns_one.symm))
  · obtain ⟨hE, he⟩ := hw
    exact Or.inr ⟨(columnsAut _ hE)⁻¹, conj_of_columns hE
      (by simpa only [firstInvolution, columns_columnsAut] using he)⟩

private theorem normalize_rotated_involution (a : MulAut CoordGroup) (ha : a ^ 2 = 1)
    (hab : (a * fixedRotation) ^ 4 = 1) :
    ∃ (i : Fin 3) (d : MulAut CoordGroup),
      MulAut.conj d a = rotatedAlphaAut i ∧ MulAut.conj d fixedRotation = fixedRotation := by
  have hab' : ((a * fixedRotation) ^ 2) ^ 2 = 1 := by rw [← pow_mul]; exact hab
  have hcols := congrArg columns hab'
  simp only [pow_two, columns_mul, columns_one, fixedRotation, columns_columnsAut] at hcols
  obtain ⟨i, j, hj⟩ := rotated_involution_certificate (columns a) (columns_square a ha) hcols
  unfold RotatedInvolutionWitness at hj
  obtain ⟨hE, hb⟩ := rotation_centralizer_certificate j
  exact ⟨i, (columnsAut _ hE)⁻¹,
    conj_of_columns hE (by simpa only [rotatedAlphaAut, columns_columnsAut] using hj),
    conj_of_columns hE (by simpa only [fixedRotation, columns_columnsAut] using hb)⟩

private abbrev PairIndex := Bool ⊕ Fin 3

private noncomputable def pairRep : PairIndex → Bool → MulAut CoordGroup
  | Sum.inl b, false => if b then firstInvolution else 1
  | Sum.inl _, true => 1
  | Sum.inr i, false => rotatedAlphaAut i
  | Sum.inr _, true => fixedRotation

private theorem pair_cover (a b : MulAut CoordGroup) (ha : a ^ 2 = 1) (hb : b ^ 3 = 1)
    (hab : (a * b) ^ 4 = 1) :
    ∃ (i : PairIndex) (e : MulAut CoordGroup),
      MulAut.conj e a = pairRep i false ∧ MulAut.conj e b = pairRep i true := by
  rcases normalize_rotation b hb with rfl | ⟨d, hd⟩
  · rcases normalize_involution a ha with rfl | ⟨e, he⟩
    · exact ⟨Sum.inl false, 1, by simp [pairRep], by simp [pairRep]⟩
    · exact ⟨Sum.inl true, e, he, by simp [pairRep]⟩
  · let a' := MulAut.conj d a
    have ha' : a' ^ 2 = 1 := by rw [← map_pow, ha, map_one]
    have hab' : (a' * fixedRotation) ^ 4 = 1 := by
      rw [← hd, ← map_mul, ← map_pow, hab, map_one]
    obtain ⟨i, e, he, hb'⟩ := normalize_rotated_involution a' ha' hab'
    refine ⟨Sum.inr i, e * d, ?_, ?_⟩
    · change MulAut.conj (e * d) a = rotatedAlphaAut i
      rw [map_mul, MulAut.mul_apply]
      exact he
    · change MulAut.conj (e * d) b = fixedRotation
      rw [map_mul, MulAut.mul_apply, hd]
      exact hb'

private def tupleCoordinates : (Fin 3 → F) ≃+ Vec where
  toFun v := (v 0, v 1, v 2)
  invFun v := ![v.1, v.2.1, v.2.2]
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv v := by rfl
  map_add' _ _ := rfl

/-- Five pairs cover the prescribed simultaneous actions on the elementary
abelian group of order eight, up to conjugating both automorphisms. -/
theorem exists_elementary_eight_pair_action_representatives :
    ∃ reps : Fin 5 → Bool → MulAut (Multiplicative (Fin 3 → ZMod 2)),
      ∀ α β : MulAut (Multiplicative (Fin 3 → ZMod 2)),
        α ^ 2 = 1 → β ^ 3 = 1 → (α * β) ^ 4 = 1 →
        ∃ (i : Fin 5) (e : MulAut (Multiplicative (Fin 3 → ZMod 2))),
          e * α * e⁻¹ = reps i false ∧ e * β * e⁻¹ = reps i true := by
  let f := MulAut.congr tupleCoordinates.toMultiplicative
  let c : PairIndex ≃ Fin 5 :=
    (Fintype.equivFin PairIndex).trans (finCongr (by decide +kernel))
  refine ⟨fun i b => f.symm (pairRep (c.symm i) b), fun α β ha hb hab => ?_⟩
  obtain ⟨j, e, hea, heb⟩ := pair_cover (f α) (f β)
    (by rw [← map_pow, ha, map_one]) (by rw [← map_pow, hb, map_one])
    (by rw [← map_mul, ← map_pow, hab, map_one])
  refine ⟨c j, f.symm e, ?_, ?_⟩
  · simpa only [MulAut.conj_apply, map_mul, map_inv, MulEquiv.symm_apply_apply, Equiv.symm_apply_apply]
      using congrArg f.symm hea
  · simpa only [MulAut.conj_apply, map_mul, map_inv, MulEquiv.symm_apply_apply, Equiv.symm_apply_apply]
      using congrArg f.symm heb

/-- info: 'Erdos1160.exists_elementary_eight_pair_action_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_elementary_eight_pair_action_representatives

end Erdos1160
