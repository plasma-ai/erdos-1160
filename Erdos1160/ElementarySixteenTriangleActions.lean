module

public import Erdos1160.TwoThreeFourKernelSixteenCount
import Erdos1160.BinaryFourInvolutionCount
import Erdos1160.HigmanLinearAutOrder
import all Erdos1160.OddFifteenActionCover
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Triangle actions on the elementary abelian group of order sixteen

Two commuting planar rotations give a Sylow three subgroup. Coordinate
changes reduce its elements to three rotation types. For each type a
linear square-zero map count bounds the admissible involution actions.
-/

@[expose] public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

namespace Erdos1160

private abbrev F := ZMod 2
private abbrev Vec := F × F × F × F
private abbrev Cols := Vec × Vec × Vec × Vec
private abbrev CoordGroup := Multiplicative Vec

private def basisVector : Fin 4 → Vec :=
  ![(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]

private def applyColumns (c : Cols) (x : Vec) : Vec :=
  x.1 • c.1 + x.2.1 • c.2.1 + x.2.2.1 • c.2.2.1 + x.2.2.2 • c.2.2.2

private def columnProduct (a b : Cols) : Cols :=
  (applyColumns a b.1, applyColumns a b.2.1, applyColumns a b.2.2.1, applyColumns a b.2.2.2)

private def identityColumns : Cols := (basisVector 0, basisVector 1, basisVector 2, basisVector 3)

private def Nondegenerate (c : Cols) : Prop := ∀ x : Vec, applyColumns c x = 0 → x = 0

private instance (c : Cols) : Decidable (Nondegenerate c) := by
  unfold Nondegenerate
  infer_instance

private def columns (a : MulAut CoordGroup) : Cols :=
  ((a (Multiplicative.ofAdd (basisVector 0))).toAdd, (a (Multiplicative.ofAdd (basisVector 1))).toAdd,
   (a (Multiplicative.ofAdd (basisVector 2))).toAdd, (a (Multiplicative.ofAdd (basisVector 3))).toAdd)

private theorem apply_columns (a : MulAut CoordGroup) (v : Vec) :
    applyColumns (columns a) v = (a (Multiplicative.ofAdd v)).toAdd := by
  let add : Vec →+ Vec := a.toAdditive.toAddMonoidHom
  let f : Vec →ₗ[F] Vec := add.toZModLinearMap 2
  have hv : v.1 • basisVector 0 + v.2.1 • basisVector 1 + v.2.2.1 • basisVector 2 +
      v.2.2.2 • basisVector 3 = v := by
    ext <;> simp [basisVector]
  change v.1 • f (basisVector 0) + v.2.1 • f (basisVector 1) + v.2.2.1 • f (basisVector 2) +
    v.2.2.2 • f (basisVector 3) = f v
  rw [← map_smul, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, ← map_add, hv]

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
  rw [apply_columns, apply_columns, apply_columns, apply_columns]
  rfl

private def columnsLinearMap (c : Cols) : Vec →ₗ[F] Vec where
  toFun := applyColumns c
  map_add' x y := by
    change (x.1 + y.1) • c.1 + (x.2.1 + y.2.1) • c.2.1 + (x.2.2.1 + y.2.2.1) • c.2.2.1 +
      (x.2.2.2 + y.2.2.2) • c.2.2.2 = _
    dsimp only [applyColumns]
    simp only [add_smul]
    abel
  map_smul' r x := by
    change (r * x.1) • c.1 + (r * x.2.1) • c.2.1 + (r * x.2.2.1) • c.2.2.1 +
      (r * x.2.2.2) • c.2.2.2 = _
    simp only [applyColumns, mul_smul, smul_add, RingHom.id_apply]

private noncomputable def columnsAut (c : Cols) (hc : Nondegenerate c) : MulAut CoordGroup :=
  (LinearEquiv.ofBijective (columnsLinearMap c) (Finite.injective_iff_bijective.mp
    (LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr hc)))).toAddEquiv.toMultiplicative

private theorem columns_columnsAut (c : Cols) (hc : Nondegenerate c) :
    columns (columnsAut c hc) = c := by
  change (applyColumns c (basisVector 0), applyColumns c (basisVector 1),
    applyColumns c (basisVector 2), applyColumns c (basisVector 3)) = c
  simp [applyColumns, basisVector]

private theorem conj_of_columns {a b : MulAut CoordGroup} {c : Cols} (hc : Nondegenerate c)
    (h : columnProduct (columns a) c = columnProduct c (columns b)) :
    MulAut.conj (columnsAut c hc)⁻¹ a = b := by
  have hm : a * columnsAut c hc = columnsAut c hc * b := columns_injective (by
    simpa only [columns_mul, columns_columnsAut] using h)
  rw [MulAut.conj_apply, inv_inv, mul_assoc, hm, inv_mul_cancel_left]

private def firstRotation : Cols :=
  ((0, 1, 0, 0), (1, 1, 0, 0), basisVector 2, basisVector 3)

private def secondRotation : Cols :=
  (basisVector 0, basisVector 1, (0, 0, 0, 1), (0, 0, 1, 1))

private def rotationPowers (c : Cols) : Fin 3 → Cols :=
  ![identityColumns, c, columnProduct c c]

private abbrev PlanarExponents := Multiplicative (ZMod 3 × ZMod 3)

private def pairedRotation (i : PlanarExponents) : Cols :=
  columnProduct (rotationPowers firstRotation ⟨i.toAdd.1.val, ZMod.val_lt _⟩)
    (rotationPowers secondRotation ⟨i.toAdd.2.val, ZMod.val_lt _⟩)

private theorem pairedRotation_nondegenerate : ∀ i : PlanarExponents, Nondegenerate (pairedRotation i) := by
  decide +kernel

private noncomputable def planarAut : PlanarExponents →* MulAut CoordGroup where
  toFun i := columnsAut (pairedRotation i) (pairedRotation_nondegenerate i)
  map_one' := columns_injective (by rw [columns_columnsAut, columns_one]; decide +kernel)
  map_mul' i j := columns_injective (by
    simp only [columns_mul, columns_columnsAut]
    exact (by decide +kernel : ∀ i j : ZMod 3 × ZMod 3,
      pairedRotation (Multiplicative.ofAdd (i + j)) =
        columnProduct (pairedRotation (Multiplicative.ofAdd i))
          (pairedRotation (Multiplicative.ofAdd j))) i.toAdd j.toAdd)

private theorem planarAut_injective : Function.Injective planarAut := by
  intro i j h
  have he := congrArg columns h
  change columns (columnsAut (pairedRotation i) (pairedRotation_nondegenerate i)) =
    columns (columnsAut (pairedRotation j) (pairedRotation_nondegenerate j)) at he
  rw [columns_columnsAut, columns_columnsAut] at he
  apply Multiplicative.toAdd.injective
  exact (by decide +kernel : ∀ i j : ZMod 3 × ZMod 3,
    pairedRotation (Multiplicative.ofAdd i) = pairedRotation (Multiplicative.ofAdd j) → i = j)
    i.toAdd j.toAdd he

private def reverseFirst : Cols :=
  (basisVector 1, basisVector 0, basisVector 2, basisVector 3)

private def reverseSecond : Cols :=
  (basisVector 0, basisVector 1, basisVector 3, basisVector 2)

private def swapPlanes : Cols :=
  (basisVector 2, basisVector 3, basisVector 0, basisVector 1)

private def rotationConjugator (i : Bool × Bool × Bool) : Cols :=
  columnProduct (if i.1 then swapPlanes else identityColumns)
    (columnProduct (if i.2.1 then reverseFirst else identityColumns)
      (if i.2.2 then reverseSecond else identityColumns))

private def rotationType : Fin 3 → Cols :=
  ![identityColumns, firstRotation, columnProduct firstRotation secondRotation]

private theorem rotationType_nondegenerate : ∀ i, Nondegenerate (rotationType i) := by
  decide +kernel

private noncomputable def rotationAut (i : Fin 3) : MulAut CoordGroup :=
  columnsAut (rotationType i) (rotationType_nondegenerate i)

private def IsRotationConjugator (i : PlanarExponents) (j : Fin 3) (r : Bool × Bool × Bool) : Prop :=
  Nondegenerate (rotationConjugator r) ∧
    columnProduct (pairedRotation i) (rotationConjugator r) =
      columnProduct (rotationConjugator r) (rotationType j)

private instance (i : PlanarExponents) (j : Fin 3) (r : Bool × Bool × Bool) :
    Decidable (IsRotationConjugator i j r) := by
  unfold IsRotationConjugator
  infer_instance

private theorem planar_rotation_certificate : ∀ i : PlanarExponents,
    ∃ j : Fin 3, ∃ r : Bool × Bool × Bool, IsRotationConjugator i j r := by
  decide +kernel

private def tupleCoordinates : (Fin 4 → F) ≃+ Vec where
  toFun v := (v 0, v 1, v 2, v 3)
  invFun v := ![v.1, v.2.1, v.2.2.1, v.2.2.2]
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv v := by rfl
  map_add' _ _ := rfl

private theorem card_mulAut_coordGroup : Nat.card (MulAut CoordGroup) = 20160 := by
  rw [Nat.card_congr (MulAut.congr tupleCoordinates.toMultiplicative.symm).toEquiv,
    Nat.card_congr AddEquiv.toMultiplicative.symm, Higman.card_addAut_eq_glCard]
  decide +kernel

private theorem normalize_rotation (b : MulAut CoordGroup) (hb : b ^ 3 = 1) :
    ∃ (i : Fin 3) (e : MulAut CoordGroup), MulAut.conj e b = rotationAut i := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let M := MulAut CoordGroup
  let : Finite M := Finite.of_injective (fun a : M => (a : CoordGroup → CoordGroup))
    DFunLike.coe_injective
  let K := planarAut.range
  have hk : Nat.card K = 3 ^ 2 := by
    rw [← Nat.card_congr (MulEquiv.ofBijective planarAut.rangeRestrict
      ⟨fun x y h => planarAut_injective (congrArg Subtype.val h), planarAut.rangeRestrict_surjective⟩).toEquiv]
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
    decide
  obtain ⟨P, hP⟩ := (IsPGroup.of_card hk).exists_le_sylow
  have hPcard : Nat.card P = 3 ^ 2 := by
    rw [P.card_eq_multiplicity, card_mulAut_coordGroup]
    decide +kernel
  have hPe : (P : Subgroup M) = K :=
    (Subgroup.eq_of_le_of_card_ge hP (hPcard.trans hk.symm).le).symm
  obtain ⟨e, he⟩ := exists_conj_mem_sylow_of_pow_eq_one P hb
  rw [hPe] at he
  obtain ⟨u, hu⟩ := MonoidHom.mem_range.mp he
  obtain ⟨i, r, hr, hcols⟩ := planar_rotation_certificate u
  let c := rotationConjugator r
  have h : MulAut.conj (columnsAut c hr)⁻¹ (planarAut u) = rotationAut i := by
    apply conj_of_columns hr
    change columnProduct (columns (columnsAut (pairedRotation u) (pairedRotation_nondegenerate u))) c =
      columnProduct c (columns (columnsAut (rotationType i) (rotationType_nondegenerate i)))
    simpa only [columns_columnsAut] using hcols
  refine ⟨i, (columnsAut c hr)⁻¹ * e, ?_⟩
  rw [map_mul, MulAut.mul_apply, ← hu]
  exact h


private abbrev ActionIndex := Σ i : Fin 3,
  {a : MulAut CoordGroup // a ^ 2 = 1 ∧ (a * rotationAut i) ^ 4 = 1}

private noncomputable def action (i : ActionIndex) : Bool → MulAut CoordGroup
  | false => i.2.val
  | true => rotationAut i.1

private theorem inner_conj_trivial (x : CoordGroup) : MulAut.conj x = 1 := by
  apply MulEquiv.ext
  intro y
  change x * y * x⁻¹ = y
  rw [mul_comm x y, mul_inv_cancel_right]

private theorem action_cover (d : TwoThreeFourLiftData CoordGroup) (hd : d.InnerAdmissible) :
    ∃ i, ∃ e : MulAut CoordGroup, ∀ t n, e (d.action t n) = action i t (e n) := by
  obtain ⟨i, e, he⟩ := normalize_rotation (d.action true) hd.action_cube
  let a := MulAut.conj e (d.action false)
  have ha : a ^ 2 = 1 := by
    rw [show a = MulAut.conj e (d.action false) from rfl,
      ← map_pow, hd.square_inner, inner_conj_trivial, map_one]
  have hab : (a * rotationAut i) ^ 4 = 1 := by
    rw [show a = MulAut.conj e (d.action false) from rfl, ← he,
      ← map_mul, ← map_pow, hd.fourth_inner, inner_conj_trivial, map_one]
  refine ⟨⟨i, a, ha, hab⟩, e, fun t n => ?_⟩
  have ht : MulAut.conj e (d.action t) = action ⟨i, a, ha, hab⟩ t := by
    cases t
    · rfl
    · exact he
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at ht
  exact DFunLike.congr_fun ht n

private theorem card_actionIndex_le : Nat.card ActionIndex ≤ 993 := by
  let : Finite (MulAut CoordGroup) := Finite.of_injective
    (fun a : MulAut CoordGroup => (a : CoordGroup → CoordGroup)) DFunLike.coe_injective
  let : Finite (Vec ≃ₗ[F] Vec) :=
    Finite.of_injective (fun f : Vec ≃ₗ[F] Vec => (f : Vec → Vec)) DFunLike.coe_injective
  let U := {f : Vec ≃ₗ[F] Vec // Function.Involutive f}
  let : Finite U := inferInstanceAs (Finite {f : Vec ≃ₗ[F] Vec // Function.Involutive f})
  let code (a : ActionIndex) : Fin 3 × U := by
    let f : Vec ≃+ Vec := a.2.val.toAdditive
    let l : Vec ≃ₗ[F] Vec :=
      { f with map_smul' := (f.toAddMonoidHom.toZModLinearMap 2).map_smul }
    refine ⟨a.1, l, fun x => ?_⟩
    have h := DFunLike.congr_fun a.2.property.1 (Multiplicative.ofAdd x)
    exact congrArg Multiplicative.toAdd h
  have hinj : Function.Injective code := by
    intro a b h
    have hi := congrArg (fun c : Fin 3 × U => c.1) h
    obtain ⟨i, a⟩ := a
    obtain ⟨j, b⟩ := b
    change i = j at hi
    subst j
    apply congrArg (Sigma.mk i)
    apply Subtype.ext
    apply MulEquiv.ext
    intro x
    exact congrArg (fun c : Fin 3 × U => Multiplicative.ofAdd (c.2.val x.toAdd)) h
  have hdim : Module.finrank F Vec = 4 := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let f : (Fin 4 → F) ≃ₗ[F] Vec :=
      { tupleCoordinates with map_smul' :=
        (tupleCoordinates.toAddMonoidHom.toZModLinearMap 2).map_smul }
    rw [← f.finrank_eq, Module.finrank_fin_fun]
  calc
    Nat.card ActionIndex ≤ Nat.card (Fin 3 × U) := Nat.card_le_card_of_injective code hinj
    _ = 3 * Nat.card U := by rw [Nat.card_prod, Nat.card_fin]
    _ ≤ 993 := Nat.mul_le_mul_left _ (card_binary_four_involutions_le hdim)

/-- The order-sixteen elementary abelian action pairs have a simultaneous
conjugacy covering with at most 993 representatives. -/
theorem exists_elementary_sixteen_triangle_action_representatives :
    ∃ (I : Type) (_ : Finite I)
      (rep : I → Bool → MulAut (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))),
      Nat.card I ≤ 993 ∧
        ∀ d : TwoThreeFourLiftData (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)),
          d.InnerAdmissible →
          ∃ i, ∃ e : MulAut (Multiplicative (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)), ∀ t n,
            e (d.action t n) = rep i t (e n) := by
  let : Finite (MulAut CoordGroup) := Finite.of_injective
    (fun a : MulAut CoordGroup => (a : CoordGroup → CoordGroup)) DFunLike.coe_injective
  exact ⟨ActionIndex, inferInstance, action, card_actionIndex_le, action_cover⟩

/-- info: 'Erdos1160.exists_elementary_sixteen_triangle_action_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_elementary_sixteen_triangle_action_representatives

end Erdos1160
