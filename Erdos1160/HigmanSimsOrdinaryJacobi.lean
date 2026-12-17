module

public import Erdos1160.HigmanSimsHomogeneousChartMarks
public import Erdos1160.HigmanSimsHallWittComparison

import Erdos1160.HigmanSimsFilteredHallWitt

meta import Lean.Elab.Tactic.Omega

/-!
# The ordinary graded Jacobi relation in marked coordinates
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup
open scoped commutatorElement

attribute [local instance] simsReadLayerCommGroup

variable {G : Type*} [Group G]

/-- The ordinary nested brackets satisfy Jacobi in every positive degree. -/
theorem simsRightHomogeneousBracket_jacobi {i j k : ℕ} (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (x : SimsReadAddLayer G i) (y : SimsReadAddLayer G j) (z : SimsReadAddLayer G k) :
    simsRightHomogeneousBracket G (i + j) k (simsRightHomogeneousBracket G i j x y) z +
      simsHomogeneousCast (SimsReadAddLayer G) (by omega : j + k + i = i + j + k)
        (simsRightHomogeneousBracket G (j + k) i (simsRightHomogeneousBracket G j k y z) x) +
      simsHomogeneousCast (SimsReadAddLayer G) (by omega : k + i + j = i + j + k)
        (simsRightHomogeneousBracket G (k + i) j (simsRightHomogeneousBracket G k i z x) y) = 0 := by
  let F := simsWeightSubgroup G
  have hb (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : ⁅F a, F b⁆ ≤ F (a + b) :=
    simsWeightSubgroup_commutator_le ha hb
  let χ := simsWeightStripMap G (i + j + k) (i + j + k + 1)
  have hχ (u : F (i + j + k)) (hu : (u : G) ∈ F (i + j + k + 1)) : χ u = 1 :=
    Subtype.ext ((QuotientGroup.eq_one_iff _).mpr hu)
  let read {a : ℕ} (u : F a) : SimsReadAddLayer G a :=
    Additive.ofMul (simsWeightStripMap G a (a + 1) u)
  have hread {a b m : ℕ} (ha : 0 < a) (hb' : 0 < b) (hm : m = a + b) (u : F a) (v : F b) :
      simsHomogeneousCast (SimsReadAddLayer G) hm.symm
          (simsRightHomogeneousBracket G a b (read u) (read v)) =
        read (simsFilteredCommutator simsWeightSubgroup_antitone hb ha hb' hm.le u v) := by
    subst m
    exact simsRightHomogeneousBracket_actual ha hb' u v
  obtain ⟨u, hu⟩ := simsWeightStripMap_surjective G i (i + 1) x.toMul
  obtain ⟨v, hv⟩ := simsWeightStripMap_surjective G j (j + 1) y.toMul
  obtain ⟨w, hw⟩ := simsWeightStripMap_surjective G k (k + 1) z.toMul
  have hx : read u = x := congrArg Additive.ofMul hu
  have hy : read v = y := congrArg Additive.ofMul hv
  have hz : read w = z := congrArg Additive.ofMul hw
  rw [← hx, ← hy, ← hz]
  change _ = (0 : SimsReadAddLayer G (i + j + k))
  have h := simsFilteredCharacter_hallWitt simsWeightSubgroup_antitone hb hi hj hk u v w χ hχ
  have hxy := hread hi hj rfl u v
  have hyz := hread hj hk rfl v w
  have hzx := hread hk hi rfl w u
  change simsRightHomogeneousBracket G i j (read u) (read v) = _ at hxy
  change simsRightHomogeneousBracket G j k (read v) (read w) = _ at hyz
  change simsRightHomogeneousBracket G k i (read w) (read u) = _ at hzx
  rw [hxy, hyz, hzx]
  rw [simsRightHomogeneousBracket_actual (Nat.add_pos_left hi j) hk]
  rw [hread (by omega : 0 < j + k) hi (by omega : i + j + k = j + k + i),
      hread (by omega : 0 < k + i) hj (by omega : i + j + k = k + i + j)]
  exact congrArg Additive.ofMul h

/-- The same relation without reindexing when all three inputs have weight one. -/
theorem simsRightHomogeneousBracket_jacobi_one (x y z : SimsReadAddLayer G 1) :
    simsRightHomogeneousBracket G 2 1 (simsRightHomogeneousBracket G 1 1 x y) z +
      simsRightHomogeneousBracket G 2 1 (simsRightHomogeneousBracket G 1 1 y z) x +
      simsRightHomogeneousBracket G 2 1 (simsRightHomogeneousBracket G 1 1 z x) y = 0 :=
  simsRightHomogeneousBracket_jacobi Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one x y z

/-- The ordinary first-layer bracket is alternating over its abelian layer. -/
theorem simsRightHomogeneousBracket_one_self (x : SimsReadAddLayer G 1) :
    simsRightHomogeneousBracket G 1 1 x x = 0 := by
  obtain ⟨u, hu⟩ := simsWeightStripMap_surjective G 1 2 x.toMul
  have hx : Additive.ofMul (simsWeightStripMap G 1 2 u) = x := congrArg Additive.ofMul hu
  rw [← hx, simsRightHomogeneousBracket_actual Nat.zero_lt_one Nat.zero_lt_one u u]
  have he : (⟨⁅(u : G), (u : G)⁆, simsWeightCommutator_mem Nat.zero_lt_one Nat.zero_lt_one
      le_rfl u.property u.property⟩ : simsWeightSubgroup G (1 + 1)) = 1 := by
    apply Subtype.ext
    simp
  rw [he, map_one]
  rfl

/-- The ordinary Jacobi relation applies directly to the first-layer
projections of any three actual chart marks. -/
theorem SimsActualWeightChart.homogeneousMark_jacobi {n : ℕ} {L : SimsWeightChartLayout n 1}
    (X : SimsActualWeightChart G L) (p q r : Fin n) :
    let x := X.homogeneousMark 1 p (L.min_weight p)
    let y := X.homogeneousMark 1 q (L.min_weight q)
    let z := X.homogeneousMark 1 r (L.min_weight r)
    simsRightHomogeneousBracket G 2 1 (simsRightHomogeneousBracket G 1 1 x y) z +
      simsRightHomogeneousBracket G 2 1 (simsRightHomogeneousBracket G 1 1 y z) x +
      simsRightHomogeneousBracket G 2 1 (simsRightHomogeneousBracket G 1 1 z x) y = 0 :=
  simsRightHomogeneousBracket_jacobi_one _ _ _

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.simsRightHomogeneousBracket_jacobi_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.simsRightHomogeneousBracket_jacobi_one

/--
info: 'Erdos1160.Higman.simsRightHomogeneousBracket_jacobi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.simsRightHomogeneousBracket_jacobi
