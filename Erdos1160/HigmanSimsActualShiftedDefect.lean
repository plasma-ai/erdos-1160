module

public import Erdos1160.HigmanSimsDefectSystem

meta import Lean.Elab.Tactic.Omega

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman.SimsDefectSystem

open Subgroup
open scoped commutatorElement

attribute [local instance] simsReadLayerCommGroup

variable {G H : Type*} [Group G] [Group H] {ξ i j : ℕ} (S : SimsDefectSystem G H ξ)

noncomputable def value (hi : 0 < i) (hj : 0 < j)
    (x : SimsReadAddLayer H i) (y : SimsReadAddLayer H j) : SimsReadAddLayer H (i + j + ξ) :=
  Additive.ofMul (S.bracketRead hi hj (Nat.add_pos_left hi j) rfl (S.lift i hi x) (S.lift j hj y))

private theorem value_read (hi : 0 < i) (hj : 0 < j) (x : SimsReadAddLayer H i) (y : SimsReadAddLayer H j)
    (v : S.F i) (w : S.F j) (hv : (v : G × H) ∈ simsWeightMatchedAtCut (S.cut i hi).high)
    (hw : (w : G × H) ∈ simsWeightMatchedAtCut (S.cut j hj).high)
    (hx : simsWeightProjection H (i + 1) (v : G × H).2 = (x.toMul : H ⧸ _))
    (hy : simsWeightProjection H (j + 1) (w : G × H).2 = (y.toMul : H ⧸ _)) :
    S.value hi hj x y = Additive.ofMul (S.bracketRead hi hj (Nat.add_pos_left hi j) rfl v w) :=
  congrArg Additive.ofMul (S.bracketRead_congr hi hj _ _ _ _ (S.lift_high i hi x) hv (S.lift_high j hj y) hw
    ((S.lift_proj i hi x).trans hx.symm) ((S.lift_proj j hj y).trans hy.symm))

private theorem lift_mul_proj (hi : 0 < i) (x x' : SimsReadAddLayer H i) :
    simsWeightProjection H (i + 1) ((S.lift i hi x * S.lift i hi x' : S.F i) : G × H).2 =
      ((x + x').toMul : H ⧸ _) := by
  change simsWeightProjection H (i + 1) ((S.lift i hi x : G × H).2 * (S.lift i hi x' : G × H).2) = _
  rw [map_mul, S.lift_proj i hi x, S.lift_proj i hi x']
  rfl

theorem value_add_left (hi : 0 < i) (hj : 0 < j)
    (x x' : SimsReadAddLayer H i) (y : SimsReadAddLayer H j) :
    S.value hi hj (x + x') y = S.value hi hj x y + S.value hi hj x' y := by
  let v := S.lift i hi x
  let v' := S.lift i hi x'
  let w := S.lift j hj y
  let hm := Nat.add_pos_left hi j
  have he := S.value_read hi hj (x + x') y (v * v') w
    ((simsWeightMatchedAtCut (S.cut i hi).high).mul_mem (S.lift_high i hi x) (S.lift_high i hi x'))
    (S.lift_high j hj y) (S.lift_mul_proj hi x x') (S.lift_proj j hj y)
  refine he.trans ?_
  let f := simsFilteredCharLeft S.anti S.bracket hi hj hm le_rfl ((S.cut (i + j) hm).read hm)
    (S.kills_next (i + j) hm) w
  exact congrArg Additive.ofMul (map_mul f v v')

theorem value_add_right (hi : 0 < i) (hj : 0 < j)
    (x : SimsReadAddLayer H i) (y y' : SimsReadAddLayer H j) :
    S.value hi hj x (y + y') = S.value hi hj x y + S.value hi hj x y' := by
  let v := S.lift i hi x
  let w := S.lift j hj y
  let w' := S.lift j hj y'
  let hm := Nat.add_pos_left hi j
  have he := S.value_read hi hj x (y + y') v (w * w') (S.lift_high i hi x)
    ((simsWeightMatchedAtCut (S.cut j hj).high).mul_mem (S.lift_high j hj y) (S.lift_high j hj y'))
    (S.lift_proj i hi x) (S.lift_mul_proj hj y y')
  refine he.trans (congrArg Additive.ofMul ?_)
  let χ := (S.cut (i + j) hm).read hm
  let f := simsFilteredCharRight S.anti S.bracket hi hj hm le_rfl χ (S.kills_next (i + j) hm) v
  have hf (z : S.F j) : f z = S.bracketRead hi hj hm rfl v z :=
    simsFilteredCharRight_apply S.anti S.bracket hi hj hm le_rfl χ (S.kills_next (i + j) hm) v z
  exact (hf (w * w')).symm.trans ((map_mul f w w').trans (congrArg₂ (· * ·) (hf w) (hf w')))

/-- The actual shifted defect, integral and biadditive on the ordinary consecutive layers. -/
noncomputable def operation : SimsHomogeneousOperation (SimsReadAddLayer H) ξ := fun i j =>
  if hi : 0 < i then
    if hj : 0 < j then
      AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (S.value hi hj x) (S.value_add_right hi hj x))
        (fun x x' => AddMonoidHom.ext fun y => S.value_add_left hi hj x x' y)
    else 0
  else 0

theorem operation_lift (hi : 0 < i) (hj : 0 < j) (x : SimsReadAddLayer H i) (y : SimsReadAddLayer H j) :
    S.operation i j x y =
      Additive.ofMul (S.bracketRead hi hj (Nat.add_pos_left hi j) rfl (S.lift i hi x) (S.lift j hj y)) := by
  simp only [operation, dite_eq_left hi, dite_eq_left hj, AddMonoidHom.mk']
  rfl

theorem operation_read (hi : 0 < i) (hj : 0 < j) (x : SimsReadAddLayer H i) (y : SimsReadAddLayer H j)
    (v : S.F i) (w : S.F j) (hv : (v : G × H) ∈ simsWeightMatchedAtCut (S.cut i hi).high)
    (hw : (w : G × H) ∈ simsWeightMatchedAtCut (S.cut j hj).high)
    (hx : simsWeightProjection H (i + 1) (v : G × H).2 = (x.toMul : H ⧸ _))
    (hy : simsWeightProjection H (j + 1) (w : G × H).2 = (y.toMul : H ⧸ _)) :
    S.operation i j x y = Additive.ofMul (S.bracketRead hi hj (Nat.add_pos_left hi j) rfl v w) :=
  (S.operation_lift hi hj x y).trans (S.value_read hi hj x y v w hv hw hx hy)

/-- Present the same operation at an arbitrary provably equal total weight. -/
theorem operation_read_cast {m : ℕ} (hi : 0 < i) (hj : 0 < j) (hm : 0 < m) (he : m = i + j)
    (x : SimsReadAddLayer H i) (y : SimsReadAddLayer H j) (v : S.F i) (w : S.F j)
    (hv : (v : G × H) ∈ simsWeightMatchedAtCut (S.cut i hi).high)
    (hw : (w : G × H) ∈ simsWeightMatchedAtCut (S.cut j hj).high)
    (hx : simsWeightProjection H (i + 1) (v : G × H).2 = (x.toMul : H ⧸ _))
    (hy : simsWeightProjection H (j + 1) (w : G × H).2 = (y.toMul : H ⧸ _)) :
    simsHomogeneousCast (SimsReadAddLayer H) (congrArg (· + ξ) he.symm) (S.operation i j x y) =
      Additive.ofMul (S.bracketRead hi hj hm he v w) := by
  subst m
  exact S.operation_read hi hj x y v w hv hw hx hy

/-- Reversing the inputs compares the same character at one fixed total weight. -/
theorem operation_skew : SimsHomogeneousSkew S.operation := by
  intro i j x y
  by_cases hi : 0 < i
  · by_cases hj : 0 < j
    · let v := S.lift i hi x
      let w := S.lift j hj y
      let m := i + j
      let hm := Nat.add_pos_left hi j
      let he : m = j + i := Nat.add_comm i j
      have hs := S.operation_read_cast hj hi hm he y x w v
        (S.lift_high j hj y) (S.lift_high i hi x) (S.lift_proj j hj y) (S.lift_proj i hi x)
      rw [S.operation_lift hi hj x y, hs]
      let χ := (S.cut m hm).read hm
      let p := simsFilteredCommutator S.anti S.bracket hi hj (le_rfl : m ≤ i + j) v w
      let q := simsFilteredCommutator S.anti S.bracket hj hi he.le w v
      have hpq : p = q⁻¹ := Subtype.ext (commutatorElement_inv (w : G × H) (v : G × H)).symm
      change Additive.ofMul (χ p) = Additive.ofMul ((χ q)⁻¹)
      rw [hpq, map_inv]
    · simp [operation, hi, hj]
  · simp [operation, hi]

/-- Diagonal vanishing holds integrally even in a layer containing 2-torsion. -/
theorem operation_self (i : ℕ) (x : SimsReadAddLayer H i) : S.operation i i x x = 0 := by
  by_cases hi : 0 < i
  · rw [S.operation_lift hi hi]
    let v := S.lift i hi x
    let p := simsFilteredCommutator S.anti S.bracket hi hi (le_rfl : i + i ≤ i + i) v v
    have hp : p = 1 := Subtype.ext (commutatorElement_self (v : G × H))
    let χ := (S.cut (i + i) (Nat.add_pos_left hi i)).read (Nat.add_pos_left hi i)
    change Additive.ofMul (χ p) = 0
    rw [hp, map_one]
    rfl
  · simp [operation, hi]

end Erdos1160.Higman.SimsDefectSystem
