module

public import Erdos1160.HigmanSimsStoredMatchedBracket

meta import Lean.Elab.Tactic.Omega

/-!
# Restricting stored words to actual mark subtuples
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open PrimePresentation Subgroup
open scoped commutatorElement

variable {G H : Type*} [Group G] [Group H]

/-- Delete positions outside the subtuple and relabel the retained positions
by the inverse of the embedding. The written order is preserved. -/
noncomputable def simsRestrictStoredOrder {n m : ℕ} (label : Fin m ↪ Fin n)
    (ord : List (Fin n)) : List (Fin m) := by
  classical
  exact ord.filterMap fun a =>
    if h : a ∈ Set.range label then some (Classical.choose h) else none

/-- Mapping the relabeled order back gives the original order filtered to the
subtuple. The statement also applies to an empty subtuple. -/
theorem simsRestrictStoredOrder_map {n m : ℕ} (label : Fin m ↪ Fin n) (ord : List (Fin n)) :
    (simsRestrictStoredOrder label ord).map label =
      ord.filter (fun a => decide (a ∈ Set.range label)) := by
  classical
  induction ord with
  | nil => rfl
  | cons a ord ih =>
    by_cases ha : a ∈ Set.range label
    · have hs : simsRestrictStoredOrder label (a :: ord) =
          Classical.choose ha :: simsRestrictStoredOrder label ord := by
        simp only [simsRestrictStoredOrder, List.filterMap_cons, dite_eq_left ha]
      have he : label (Classical.choose ha) = a := Classical.choose_spec ha
      rw [hs, List.map_cons, he, ih]
      rw [List.filter_cons_of_pos (by simpa only [decide_eq_true_eq] using ha)]
    · have hs : simsRestrictStoredOrder label (a :: ord) = simsRestrictStoredOrder label ord := by
        simp only [simsRestrictStoredOrder, List.filterMap_cons, dite_eq_right ha]
      rw [hs, ih]
      rw [List.filter_cons_of_neg (by simpa only [decide_eq_true_eq] using ha)]

private theorem simsEvalStoredWord_cons {n : ℕ} (x : Fin n → G) (c : Fin n → ℕ)
    (a : Fin n) (ord : List (Fin n)) :
    evalPowerWord x (simsStoredCoefficientWord (a :: ord) c) =
      x a ^ c a * evalPowerWord x (simsStoredCoefficientWord ord c) := by
  by_cases h : c a = 0
  · have hf : (a :: ord).filter (fun j => decide (c j ≠ 0)) =
        ord.filter (fun j => decide (c j ≠ 0)) := by simp [h]
    simp only [simsStoredCoefficientWord, hf, h, pow_zero, one_mul]
  · have hf : (a :: ord).filter (fun j => decide (c j ≠ 0)) =
        a :: ord.filter (fun j => decide (c j ≠ 0)) := by simp [h]
    simp only [simsStoredCoefficientWord, hf, evalPowerWord, List.map_cons, List.prod_cons]

/-- Restricting coefficients and relabeling an order does not change the
actual evaluation when every removed coefficient is zero. -/
theorem simsEvalStoredWord_restrict {n m : ℕ} (label : Fin m ↪ Fin n)
    (X : Fin n → G) (x : Fin m → G) (hmark : ∀ a, x a = X (label a))
    (ord : List (Fin n)) (c : Fin n → ℕ) (hzero : ∀ a ∉ Set.range label, c a = 0) :
    evalPowerWord x (simsStoredCoefficientWord (simsRestrictStoredOrder label ord) (c ∘ label)) =
      evalPowerWord X (simsStoredCoefficientWord ord c) := by
  classical
  induction ord with
  | nil => rfl
  | cons a ord ih =>
    by_cases ha : a ∈ Set.range label
    · let i := Classical.choose ha
      have hi : label i = a := Classical.choose_spec ha
      have hs : simsRestrictStoredOrder label (a :: ord) = i :: simsRestrictStoredOrder label ord := by
        simp only [simsRestrictStoredOrder, List.filterMap_cons, dite_eq_left ha, i]
      rw [hs, simsEvalStoredWord_cons, simsEvalStoredWord_cons, ih, hmark i]
      change X (label i) ^ c (label i) * _ = X a ^ c a * _
      rw [hi]
    · have hs : simsRestrictStoredOrder label (a :: ord) = simsRestrictStoredOrder label ord := by
        simp only [simsRestrictStoredOrder, List.filterMap_cons, dite_eq_right ha]
      rw [hs, simsEvalStoredWord_cons, hzero a ha, pow_zero, one_mul, ih]

/-- A stored row yields the corresponding row for a subtuple containing
all marks at or above its bracket weight. -/
noncomputable def SimsStoredBracketRow.restrict {n m ρ ξ : ℕ}
    {X : Fin n → G} {Y : Fin n → H} {weight : Fin n → ℕ} {ord : List (Fin n)} {a b : G × H}
    (r : SimsStoredBracketRow X Y weight ord ρ ξ a b) (label : Fin m ↪ Fin n)
    (x : Fin m → G) (y : Fin m → H) (hx : ∀ i, x i = X (label i))
    (hy : ∀ i, y i = Y (label i)) (hweight : ∀ i ∉ Set.range label, weight i < ρ) :
    SimsStoredBracketRow x y (weight ∘ label) (simsRestrictStoredOrder label ord) ρ ξ a b where
  coeff₀ := r.coeff₀ ∘ label
  coeff₁ := r.coeff₁ ∘ label
  realizes₀ := r.realizes₀.trans (simsEvalStoredWord_restrict label X x hx ord r.coeff₀
    (fun i hi => (r.below i (hweight i hi)).1)).symm
  realizes₁ := r.realizes₁.trans (simsEvalStoredWord_restrict label Y y hy ord r.coeff₁
    (fun i hi => (r.below i (hweight i hi)).2)).symm
  below := fun i hi => r.below (label i) hi
  prefix_eq := fun i hi hj => r.prefix_eq (label i) hi hj

/-- Restrict either triangular orientation to a subtuple containing all
marks from a lower bound on the bracket weight onward. -/
noncomputable def SimsStoredBracketRowInEitherOrder.restrictTail {n m ρ ξ k : ℕ}
    {X : Fin n → G} {Y : Fin n → H} {weight : Fin n → ℕ} {ord : List (Fin n)} {a b : G × H}
    (r : SimsStoredBracketRowInEitherOrder X Y weight ord ρ ξ a b) (label : Fin m ↪ Fin n)
    (x : Fin m → G) (y : Fin m → H) (hx : ∀ i, x i = X (label i))
    (hy : ∀ i, y i = Y (label i)) (hρ : k ≤ ρ)
    (htail : ∀ i, k ≤ weight i → i ∈ Set.range label) :
    SimsStoredBracketRowInEitherOrder x y (weight ∘ label) (simsRestrictStoredOrder label ord) ρ ξ a b := by
  have hweight (i : Fin n) (hi : i ∉ Set.range label) : weight i < ρ :=
    (lt_of_not_ge fun h => hi (htail i h)).trans_le hρ
  cases r with
  | inl f => exact Sum.inl (f.restrict label x y hx hy hweight)
  | inr f => exact Sum.inr (f.restrict label x y hx hy hweight)

/-- One global table of earlier bracket rows supplies the actual matched
commutator inclusion. Its rows are restricted to the target marked tuple
without assuming any projected word identities. -/
theorem simsWeightMatchedPairs_commutator_le_of_chartRows [Finite G] [Finite H]
    {i j ξ n m₀ m₁ m : ℕ} (hi : 0 < i) (hj : 0 < j)
    (eᵢ : simsWeightStrip G i (i + ξ) ≃* simsWeightStrip H i (i + ξ))
    (eⱼ : simsWeightStrip G j (j + ξ) ≃* simsWeightStrip H j (j + ξ))
    (e : simsWeightStrip G (i + j) (i + j + ξ) ≃* simsWeightStrip H (i + j) (i + j + ξ))
    (xᵢ : Fin m₀ → simsWeightSubgroup G i) (yᵢ : Fin m₀ → simsWeightSubgroup H i)
    (xⱼ : Fin m₁ → simsWeightSubgroup G j) (yⱼ : Fin m₁ → simsWeightSubgroup H j)
    (x : Fin m → simsWeightSubgroup G (i + j)) (y : Fin m → simsWeightSubgroup H (i + j))
    (hgenᵢ : closure (Set.range xᵢ) = ⊤) (hgenⱼ : closure (Set.range xⱼ) = ⊤)
    (hgen : closure (Set.range x) = ⊤)
    (heᵢ : ∀ a, eᵢ (simsWeightStripMap G i (i + ξ) (xᵢ a)) = simsWeightStripMap H i (i + ξ) (yᵢ a))
    (heⱼ : ∀ a, eⱼ (simsWeightStripMap G j (j + ξ) (xⱼ a)) = simsWeightStripMap H j (j + ξ) (yⱼ a))
    (he : ∀ a, e (simsWeightStripMap G (i + j) (i + j + ξ) (x a)) =
      simsWeightStripMap H (i + j) (i + j + ξ) (y a))
    (labelᵢ : Fin m₀ ↪ Fin n) (labelⱼ : Fin m₁ ↪ Fin n) (label : Fin m ↪ Fin n)
    (X : Fin n → G) (Y : Fin n → H) (weight : Fin n → ℕ) (ord : List (Fin n))
    (hxᵢ : ∀ a, (xᵢ a : G) = X (labelᵢ a)) (hyᵢ : ∀ a, (yᵢ a : H) = Y (labelᵢ a))
    (hxⱼ : ∀ a, (xⱼ a : G) = X (labelⱼ a)) (hyⱼ : ∀ a, (yⱼ a : H) = Y (labelⱼ a))
    (hx : ∀ a, (x a : G) = X (label a)) (hy : ∀ a, (y a : H) = Y (label a))
    (hweightᵢ : ∀ a, i ≤ weight (labelᵢ a)) (hweightⱼ : ∀ a, j ≤ weight (labelⱼ a))
    (hweight : ∀ a, i + j ≤ weight (label a))
    (hweight₀ : ∀ a, X a ∈ simsWeightSubgroup G (weight a))
    (hweight₁ : ∀ a, Y a ∈ simsWeightSubgroup H (weight a))
    (htail : ∀ a, i + j ≤ weight a → a ∈ Set.range label)
    (row : ∀ a b, SimsStoredBracketRowInEitherOrder X Y weight ord (weight a + weight b) ξ
      (X a, Y a) (X b, Y b)) :
    ⁅simsWeightMatchedPairs eᵢ, simsWeightMatchedPairs eⱼ⁆ ≤ simsWeightMatchedPairs e := by
  refine simsWeightMatchedPairs_commutator_le_of_storedRows hi hj eᵢ eⱼ e xᵢ yᵢ xⱼ yⱼ x y
    hgenᵢ hgenⱼ hgen heᵢ heⱼ he (weight ∘ labelᵢ) (weight ∘ labelⱼ) (weight ∘ label)
    (simsRestrictStoredOrder label ord) hweightᵢ hweightⱼ hweight ?_ ?_ ?_ ?_ ?_
  · intro a
    simpa only [hx a, Function.comp_apply] using hweight₀ (label a)
  · intro a
    simpa only [hy a, Function.comp_apply] using hweight₁ (label a)
  · intro a b
    have hρ : i + j ≤ weight (label b) + weight (labelᵢ a) := by
      have hb := hweight b
      omega
    simpa only [hx b, hy b, hxᵢ a, hyᵢ a, Function.comp_apply] using
      (row (label b) (labelᵢ a)).restrictTail label (fun l => (x l : G)) (fun l => (y l : H)) hx hy hρ htail
  · intro a b
    have hρ : i + j ≤ weight (label b) + weight (labelⱼ a) := by
      have hb := hweight b
      omega
    simpa only [hx b, hy b, hxⱼ a, hyⱼ a, Function.comp_apply] using
      (row (label b) (labelⱼ a)).restrictTail label (fun l => (x l : G)) (fun l => (y l : H)) hx hy hρ htail
  · intro a b
    have hρ : i + j ≤ weight (labelᵢ a) + weight (labelⱼ b) :=
      Nat.add_le_add (hweightᵢ a) (hweightⱼ b)
    simpa only [hxᵢ a, hyᵢ a, hxⱼ b, hyⱼ b, Function.comp_apply] using
      (row (labelᵢ a) (labelⱼ b)).restrictTail label (fun l => (x l : G)) (fun l => (y l : H)) hx hy hρ htail

end Erdos1160.Higman
