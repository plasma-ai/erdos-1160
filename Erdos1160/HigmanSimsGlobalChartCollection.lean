module

public import Erdos1160.HigmanSimsActualWeightChart
public import Erdos1160.PrimeRelativeNormalForm

import all Erdos1160.HigmanSimsStoredChartWeightAttachment
import all Erdos1160.HigmanSimsStoredChartWords

/-!
# One fixed triangular collection order for the actual weighted chart
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation
open scoped commutatorElement

variable {G A : Type*} [Group G] [Group A]
variable {n k : ℕ} {layout : SimsWeightChartLayout n k}

/-- A prefix of the weighted marking lies between the weight of its next
mark and the succeeding weight subgroup. -/
theorem SimsActualWeightChart.prefix_between [Group.IsNilpotent G]
    (X : SimsActualWeightChart G layout) (a : Fin n) :
    (simsWeightSubgroup G (layout.weight a + 1)).comap (simsWeightSubgroup G k).subtype ≤
        generatorPrefix X.mark a.val ∧
      generatorPrefix X.mark a.val ≤
        (simsWeightSubgroup G (layout.weight a)).comap (simsWeightSubgroup G k).subtype := by
  constructor
  · have hk : k ≤ layout.weight a + 1 := (layout.min_weight a).trans (Nat.le_succ _)
    rw [← X.kernel_eq hk]
    apply closure_mono
    apply Set.image_mono
    intro b hb
    change b.val < a.val
    by_contra hn
    have hle : a ≤ b := Nat.le_of_not_gt hn
    exact Nat.not_succ_le_self (layout.weight a) (hb.trans (layout.antitone_weight hle))
  · rw [generatorPrefix, closure_le]
    rintro _ ⟨b, hb, rfl⟩
    exact simsWeightSubgroup_antitone
      (layout.antitone_weight (show b ≤ a from Nat.le_of_lt hb)) (X.mark_weight b)

/-- Each prefix of the flattened weighted chart is normal in its ambient
weight subgroup. Conjugation changes a prefix element only at higher weights. -/
theorem SimsActualWeightChart.prefix_normal [Group.IsNilpotent G]
    (X : SimsActualWeightChart G layout) (a : Fin n) : (generatorPrefix X.mark a.val).Normal := by
  obtain ⟨hker, hweight⟩ := X.prefix_between a
  apply commutator_top_right_le_iff.mp
  apply commutator_le.mpr
  intro u hu v _
  apply hker
  change ⁅(u : G), (v : G)⁆ ∈ simsWeightSubgroup G (layout.weight a + 1)
  have hv : (v : G) ∈ simsWeightSubgroup G 1 := mem_top _
  exact simsWeightCommutator_mem (layout.positive.trans_le (layout.min_weight a)) Nat.zero_lt_one
    le_rfl (hweight hu) hv

/-- The exact relative index puts the power of a mark inside its preceding
prefix. This support is fixed in the global collection order. -/
theorem SimsActualWeightChart.power_mem_prefix [Group.IsNilpotent G]
    (X : SimsActualWeightChart G layout) (a : Fin n) : X.mark a ^ X.rawRadix a ∈ generatorPrefix X.mark a.val := by
  let : (generatorPrefix X.mark a.val).Normal := X.prefix_normal a
  exact (generatorPrefix X.mark a.val).pow_relIndex_mem
    (mem_generatorPrefix X.mark a (Nat.lt_succ_self _))

/-- The heavier marks form an initial segment in the same fixed order. -/
theorem SimsActualWeightChart.exists_weight_prefix [Group.IsNilpotent G]
    (X : SimsActualWeightChart G layout) {j : ℕ} (hj : k ≤ j) :
    ∃ q : ℕ, q ≤ n ∧ (∀ a : Fin n, a.val < q ↔ j ≤ layout.weight a) ∧
      generatorPrefix X.mark q = (simsWeightSubgroup G j).comap (simsWeightSubgroup G k).subtype := by
  obtain ⟨q, hq⟩ := exists_simsWeightCut_prefix layout.weight layout.antitone_weight j
  have hlt (a : Fin n) : a.val < min q n ↔ j ≤ layout.weight a := by
    rw [lt_min_iff, hq a]
    exact ⟨And.left, fun ha => ⟨ha, a.isLt⟩⟩
  refine ⟨min q n, min_le_right _ _, hlt, ?_⟩
  rw [generatorPrefix, show {a : Fin n | a.val < min q n} = {a | j ≤ layout.weight a} from Set.ext hlt]
  exact X.kernel_eq hj

private theorem simsRelativePrefixWord_eq_full {d n : ℕ} (x : Fin n → A) (r : Fin n → ℕ)
    (hd : d ≤ n) (u : (i : Fin d) → Fin (r (Fin.castLE hd i))) (v : (i : Fin n) → Fin (r i))
    (hagree : ∀ i : Fin d, (v (Fin.castLE hd i)).val = (u i).val)
    (hzero : ∀ i : Fin n, d ≤ i.val → (v i).val = 0) :
    relativePrefixWord x r le_rfl v = relativePrefixWord x r hd u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  unfold relativePrefixWord
  simp only [Fin.castLE_refl]
  rw [List.ofFn_add, List.prod_append]
  have htail : (fun i : Fin m => x (i.natAdd d) ^ (v (i.natAdd d)).val) = fun _ => 1 := by
    funext i
    rw [hzero _ (Nat.le_add_right d i.val), pow_zero]
  rw [htail, List.ofFn_const, List.prod_replicate, one_pow, mul_one]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  change x (Fin.castLE hd i) ^ (v (Fin.castLE hd i)).val = x (Fin.castLE hd i) ^ (u i).val
  rw [hagree i]

/-- The single global digit normal form sends membership in a prefix to zero
digits at all later positions. -/
theorem SimsActualWeightChart.exists_normalForm_with_prefix_support [Finite G] [Group.IsNilpotent G]
    (X : SimsActualWeightChart G layout) :
    ∃ E : ((i : Fin n) → Fin (X.rawRadix i)) ≃ simsWeightSubgroup G k,
      (∀ a, E a = relativePrefixWord X.mark X.rawRadix le_rfl a) ∧
      ∀ (d : ℕ) (_hd : d ≤ n) (g : simsWeightSubgroup G k), g ∈ generatorPrefix X.mark d →
        ∀ i : Fin n, d ≤ i.val → (E.symm g i).val = 0 := by
  have hn (a : Fin n) : X.mark a ∈ normalizer (generatorPrefix X.mark a.val : Set (simsWeightSubgroup G k)) := by
    let : (generatorPrefix X.mark a.val).Normal := X.prefix_normal a
    rw [normalizer_eq_top]
    exact mem_top _
  obtain ⟨E, hE⟩ := exists_relativeNormalForm X.mark X.rawRadix X.rawRadix_pos X.generates
    hn X.power_mem_prefix (fun _ => rfl)
  refine ⟨E, hE, ?_⟩
  intro d hd g hg
  obtain ⟨u, hu⟩ := exists_relativePrefixWord X.mark X.rawRadix X.rawRadix_pos hn X.power_mem_prefix hd hg
  let v (i : Fin n) : Fin (X.rawRadix i) :=
    if h : i.val < d then u ⟨i.val, h⟩ else ⟨0, X.rawRadix_pos i⟩
  have hstart (i : Fin d) : (v (Fin.castLE hd i)).val = (u i).val := by
    simp only [v, Fin.val_castLE, dite_eq_left i.isLt, Fin.eta]
  have hend (i : Fin n) (hi : d ≤ i.val) : (v i).val = 0 := by
    simp only [v, dite_eq_right (Nat.not_lt_of_ge hi)]
  have hv : E v = g := (hE v).trans ((simsRelativePrefixWord_eq_full X.mark X.rawRadix hd u v
    hstart hend).trans hu.symm)
  intro i hi
  rw [← hv, E.symm_apply_apply]
  exact hend i hi

private theorem simsEvalStoredCoefficientWord_finRange (x : Fin n → A) (c : Fin n → ℕ) :
    evalPowerWord x (simsStoredCoefficientWord (List.finRange n) c) =
      (List.ofFn fun i => x i ^ c i).prod := by
  rw [eval_simsStoredCoefficientWord, ← List.ofFn_id, List.map_ofFn, evalPowerWord, List.map_ofFn]
  rfl

/-- A single bounded collection order supplies all stored power and bracket
rows. A power has support strictly before its mark. A bracket has support
at weights at least the sum of its input weights. -/
theorem SimsActualWeightChart.exists_stored_chart [Finite G] [Group.IsNilpotent G]
    (X : SimsActualWeightChart G layout) :
    ∃ Y : SimsStoredWeightChart G layout (List.finRange n),
      Y.actual = X ∧ (∀ a b, Y.power a b < X.rawRadix b) ∧
      ∀ a b c, Y.bracket a b c < X.rawRadix c := by
  obtain ⟨E, hE, hpref⟩ := X.exists_normalForm_with_prefix_support
  let coeff (g : simsWeightSubgroup G k) (a : Fin n) : ℕ := (E.symm g a).val
  have hword (g : simsWeightSubgroup G k) :
      g = evalPowerWord X.mark (simsStoredCoefficientWord (List.finRange n) (coeff g)) := by
    calc
      _ = E (E.symm g) := (E.apply_symm_apply g).symm
      _ = relativePrefixWord X.mark X.rawRadix le_rfl (E.symm g) := hE _
      _ = _ := by
        rw [simsEvalStoredCoefficientWord_finRange]
        rfl
  let power (a : Fin n) := coeff (X.mark a ^ X.rawRadix a)
  let bracket (a b : Fin n) := coeff (inverseFirstCommutator (X.mark a) (X.mark b))
  have hpower_support (a b : Fin n) (hb : power a b ≠ 0) : b < a := by
    by_contra h
    exact hb (hpref a.val a.isLt.le _ (X.power_mem_prefix a) b (Fin.le_iff_val_le_val.mp (le_of_not_gt h)))
  have hbracket_weight (a b c : Fin n) (hc : layout.weight c < layout.weight a + layout.weight b) :
      bracket a b c = 0 := by
    let d := layout.weight a + layout.weight b
    have hd : k ≤ d := (layout.min_weight a).trans (Nat.le_add_right _ _)
    obtain ⟨l, hl, hw, hkernel⟩ := X.exists_weight_prefix hd
    have hbr : inverseFirstCommutator (X.mark a) (X.mark b) ∈ generatorPrefix X.mark l := by
      rw [hkernel]
      change ⁅(X.mark a : G)⁻¹, (X.mark b : G)⁻¹⁆ ∈ simsWeightSubgroup G d
      exact simsWeightCommutator_mem (layout.positive.trans_le (layout.min_weight a))
        (layout.positive.trans_le (layout.min_weight b)) le_rfl (inv_mem (X.mark_weight a))
        (inv_mem (X.mark_weight b))
    have hlc : l ≤ c.val := Nat.le_of_not_gt fun h => (not_le_of_gt hc) ((hw c).mp h)
    exact hpref l hl _ hbr c hlc
  let Y : SimsStoredWeightChart G layout (List.finRange n) :=
    { actual := X
      power := power
      power_support := hpower_support
      power_realized := fun _ => hword _
      bracket := bracket
      bracket_realized := fun _ _ _ => hword _
      bracket_weight := hbracket_weight }
  exact ⟨Y, rfl, fun a b => (E.symm (X.mark a ^ X.rawRadix a) b).isLt,
    fun a b c => (E.symm (inverseFirstCommutator (X.mark a) (X.mark b)) c).isLt⟩

end Erdos1160.Higman
