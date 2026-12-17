module

public import Erdos1160.HigmanSimsRealizedCurrentCount
public import Erdos1160.HigmanSimsPrefixInduction

import Erdos1160.HigmanSimsChartCodeCount
import Erdos1160.HigmanSimsActualShiftedDefectChart
import Mathlib.Data.Fintype.EquivFin

meta import Lean.Elab.Tactic.Omega

/-!
# Counting realized Sims prefixes by their actual current fibers
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {R : Type} [Group R] [Group.IsNilpotent R]
variable {n s : ℕ} {L : SimsWeightChartLayout n 1}
variable {P : SimsCurrentSites L s} {Z : SimsStoredWeightChart R L (List.finRange n)}

abbrev SimsBoundedBracketArray (Z : SimsStoredWeightChart R L (List.finRange n)) :=
  (p q t : Fin n) → Fin (Z.actual.rawRadix t)

/-- Encode the bracket rows through excess k, including the fixed leading rows. -/
noncomputable def SimsCurrentWitness.prefixDigits (W : SimsCurrentWitness P Z 1) (k : ℕ) :
    (p q t : Fin n) → Fin (Z.actual.rawRadix t) := fun p q t =>
  if h : p < q ∧ L.weight p + L.weight q ≤ L.weight t ∧ L.weight t - (L.weight p + L.weight q) < k + 1 then
    ⟨W.chart.bracket p q t, (W.bounded p q h.1 t).trans_eq
      (W.chart.actual.rawRadix_eq_of_blocks Z.actual W.prior.layer_blocks t (SimsCurrentWitness.cap t))⟩
  else ⟨0, Z.actual.rawRadix_pos t⟩

/-- Distinct bounded bracket prefixes realized by charts with common leading data. -/
abbrev SimsRealizedBracketPrefix (P : SimsCurrentSites L s)
    (Z : SimsStoredWeightChart R L (List.finRange n)) (k : ℕ) :=
  Set.range (fun W : SimsCurrentWitness P Z 1 => W.prefixDigits k)

namespace SimsRealizedBracketPrefix

noncomputable def trim (k : ℕ) (v : SimsBoundedBracketArray Z) : SimsBoundedBracketArray Z :=
  fun p q t =>
    if L.weight t - (L.weight p + L.weight q) < k + 1 then v p q t else ⟨0, Z.actual.rawRadix_pos t⟩

theorem trim_prefix (k : ℕ) (W : SimsCurrentWitness P Z 1) :
    trim k (W.prefixDigits (k + 1)) = W.prefixDigits k := by
  funext p q t
  by_cases h : L.weight t - (L.weight p + L.weight q) < k + 1
  · have hh := Nat.lt_succ_of_lt h
    simp [trim, SimsCurrentWitness.prefixDigits, h, hh]
  · simp [trim, SimsCurrentWitness.prefixDigits, h]

/-- Forget the most recent excess of the realized prefix. -/
noncomputable def restrict (k : ℕ) (x : SimsRealizedBracketPrefix P Z (k + 1)) :
    SimsRealizedBracketPrefix P Z k := by
  refine ⟨trim k x.val, ?_⟩
  obtain ⟨W, hW⟩ := x.property
  exact ⟨W, (trim_prefix k W).symm.trans (congrArg (trim k) hW)⟩

private noncomputable def witness {k : ℕ} (x : SimsRealizedBracketPrefix P Z k) :
    SimsCurrentWitness P Z 1 :=
  Classical.choose x.property

private theorem witness_spec {k : ℕ} (x : SimsRealizedBracketPrefix P Z k) :
    (witness x).prefixDigits k = x.val := Classical.choose_spec x.property

private theorem prior_of_eq (k : ℕ) (W V : SimsCurrentWitness P Z 1)
    (h : W.prefixDigits k = V.prefixDigits k) :
    SimsStoredChartPrefix W.chart V.chart (Finset.univ.sup L.weight + 1) (k + 1) := by
  refine ⟨(W.commonPrefix V).layer_blocks, (W.commonPrefix V).power, ?_⟩
  intro p q hpq t ht hlt
  have he := congrArg (fun c : SimsBoundedBracketArray Z => (c p q t).val) h
  simpa only [SimsCurrentWitness.prefixDigits, dite_eq_left (And.intro hpq (And.intro ht hlt))] using he

/-- A prefix that reaches every possible excess determines the ambient group. -/
theorem mulEquiv_of_prefixDigits_eq (k : ℕ) (W V : SimsCurrentWitness P Z 1)
    (hweight : ∀ t, L.weight t < k + 1)
    (h : W.prefixDigits k = V.prefixDigits k) : Nonempty (W.carrier ≃* V.carrier) := by
  have hp := prior_of_eq k W V h
  refine W.chart.mulEquiv V.chart (fun j => ?_) hp.power (fun a b hab t => ?_)
  · apply List.ofFn_inj.mpr
    funext p
    have hloc := L.locate_weight j p
    have hpos := L.min_weight (L.locate j p)
    have hcap := SimsCurrentWitness.cap (L := L) (L.locate j p)
    exact congrFun (List.ofFn_inj.mp (hp.layer_blocks j (by omega) (by omega))) p
  · by_cases hsum : L.weight a + L.weight b ≤ L.weight t
    · exact hp.bracket a b hab t hsum ((Nat.sub_le _ _).trans_lt (hweight t))
    · exact (W.chart.bracket_weight a b t (Nat.lt_of_not_ge hsum)).trans
        (V.chart.bracket_weight a b t (Nat.lt_of_not_ge hsum)).symm

private noncomputable def extendWitness (k : ℕ) (p : SimsRealizedBracketPrefix P Z k)
    (x : {q : SimsRealizedBracketPrefix P Z (k + 1) // restrict k q = p}) :
    SimsCurrentWitness P (witness p).chart (k + 1) := by
  let W := witness x.val
  have hx : W.prefixDigits k = (witness p).prefixDigits k := calc
    _ = trim k (W.prefixDigits (k + 1)) := (trim_prefix k W).symm
    _ = trim k x.val.val := congrArg (trim k) (witness_spec x.val)
    _ = p.val := congrArg Subtype.val x.property
    _ = _ := (witness_spec p).symm
  exact { carrier := W.carrier
          group := W.group
          finite := W.finite
          nilpotent := W.nilpotent
          chart := W.chart
          prior := prior_of_eq k W (witness p) hx
          boundedPower := W.boundedPower
          bounded := W.bounded
          second := W.second
          third := W.third }

private theorem card_extension_le (k : ℕ) (p : SimsRealizedBracketPrefix P Z k) :
    Nat.card {q : SimsRealizedBracketPrefix P Z (k + 1) // restrict k q = p} ≤
      Nat.card (SimsRealizedCurrentFiber P (witness p).chart (k + 1)) := by
  let F := {q : SimsRealizedBracketPrefix P Z (k + 1) // restrict k q = p}
  let encode (x : F) : SimsRealizedCurrentFiber P (witness p).chart (k + 1) :=
    ⟨(extendWitness k p x).slice, ⟨extendWitness k p x, rfl⟩⟩
  apply Nat.card_le_card_of_injective encode
  intro x y hxy
  apply Subtype.ext
  apply Subtype.ext
  rw [← witness_spec x.val, ← witness_spec y.val]
  funext a b t
  by_cases h : a < b ∧ L.weight a + L.weight b ≤ L.weight t ∧ L.weight t - (L.weight a + L.weight b) < k + 1 + 1
  · simp only [SimsCurrentWitness.prefixDigits, dite_eq_left h]
    apply Fin.ext
    by_cases hk : L.weight t - (L.weight a + L.weight b) < k + 1
    · exact ((extendWitness k p x).prior.bracket a b h.1 t h.2.1 hk).trans
        ((extendWitness k p y).prior.bracket a b h.1 t h.2.1 hk).symm
    · have ht : L.weight t = L.weight a + L.weight b + (k + 1) := by omega
      obtain ⟨u, hu⟩ := L.locate_of_weight ht
      have hslice := congrArg Subtype.val hxy
      have hval := congrArg Fin.val (congrFun (congrFun (congrFun (congrFun hslice a) b) h.1) u)
      change (witness x.val).chart.bracket a b (L.locate _ u) =
        (witness y.val).chart.bracket a b (L.locate _ u) at hval
      simpa only [hu] using hval
  · simp only [SimsCurrentWitness.prefixDigits, dite_eq_right h]

private theorem leading_subsingleton : Subsingleton (SimsRealizedBracketPrefix P Z 0) := by
  constructor
  intro x y
  apply Subtype.ext
  rw [← witness_spec x, ← witness_spec y]
  funext a b t
  by_cases h : a < b ∧ L.weight a + L.weight b ≤ L.weight t ∧ L.weight t - (L.weight a + L.weight b) < 0 + 1
  · simp only [SimsCurrentWitness.prefixDigits, dite_eq_left h]
    apply Fin.ext
    exact (witness x).commonPrefix (witness y) |>.bracket a b h.1 t h.2.1 h.2.2
  · simp only [SimsCurrentWitness.prefixDigits, dite_eq_right h]

/-- Uniform bounds for the realized current fibers multiply along the prefixes. -/
theorem card_le_currentFiber_product (budget : ℕ → ℕ) (k : ℕ)
    (hbudget : ∀ j, j < k → ∀ W : SimsCurrentWitness P Z 1,
      Nat.card (SimsRealizedCurrentFiber P W.chart (j + 1)) ≤ budget j) :
    Nat.card (SimsRealizedBracketPrefix P Z k) ≤ ∏ j ∈ Finset.range k, budget j := by
  let : Subsingleton (SimsRealizedBracketPrefix P Z 0) := leading_subsingleton
  have hzero : Nat.card (SimsRealizedBracketPrefix P Z 0) ≤ 1 := by
    let : Fintype (SimsRealizedBracketPrefix P Z 0) := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
  exact (card_simsPrefixFamilies_le (restrict (P := P) (Z := Z)) budget k
    (fun j hj x => (card_extension_le j x).trans (hbudget j hj (witness x)))).trans
    (by simpa only [one_mul] using Nat.mul_le_mul_right (∏ j ∈ Finset.range k, budget j) hzero)

end SimsRealizedBracketPrefix

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsRealizedBracketPrefix.mulEquiv_of_prefixDigits_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsRealizedBracketPrefix.mulEquiv_of_prefixDigits_eq

/--
info: 'Erdos1160.Higman.SimsRealizedBracketPrefix.card_le_currentFiber_product' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsRealizedBracketPrefix.card_le_currentFiber_product
