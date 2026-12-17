module

public import Erdos1160.HigmanSimsMarkedStrip

meta import Lean.Elab.Tactic.Omega

/-!
# Projection of the recorded Sims words
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation

variable {G H Q R : Type*} [Group G] [Group H] [Group Q] [Group R]

/-- Remove zero digits while retaining the order of the stored marking. -/
def simsStoredCoefficientWord {n : ℕ} (ord : List (Fin n)) (c : Fin n → ℕ) :
    List (Fin n × ℕ) :=
  (ord.filter fun a => decide (c a ≠ 0)).map fun a => (a, c a)

/-- Remove the digits of marks killed by the cut. -/
def simsCutCoefficient {n : ℕ} (weight : Fin n → ℕ) (cut : ℕ) (c : Fin n → ℕ)
    (a : Fin n) : ℕ :=
  if weight a < cut then c a else 0

private theorem mem_simsStoredCoefficientWord {n : ℕ} {ord : List (Fin n)} {c : Fin n → ℕ}
    {a : Fin n × ℕ} (ha : a ∈ simsStoredCoefficientWord ord c) : a.1 ∈ ord ∧ c a.1 ≠ 0 := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  simpa only [List.mem_filter, decide_eq_true_eq] using hb

private theorem eval_simsStoredCoefficientWord {n : ℕ} (x : Fin n → G) (ord : List (Fin n))
    (c : Fin n → ℕ) : evalPowerWord x (simsStoredCoefficientWord ord c) =
      evalPowerWord x (ord.map fun a => (a, c a)) := by
  induction ord with
  | nil => rfl
  | cons a ord ih =>
    by_cases ha : c a = 0
    · simpa [simsStoredCoefficientWord, evalPowerWord, List.filter_cons, ha] using ih
    · simpa [simsStoredCoefficientWord, evalPowerWord, List.filter_cons, ha] using
        congrArg (fun z => x a ^ c a * z) ih

/-- Removing killed marks leaves the evaluation of a stored word unchanged
in the quotient, in either collection order. -/
theorem eval_simsStoredCoefficientWord_cut {n : ℕ} (x : Fin n → G) (weight : Fin n → ℕ)
    (cut : ℕ) (hkill : ∀ a, cut ≤ weight a → x a = 1) (ord : List (Fin n)) (c : Fin n → ℕ) :
    evalPowerWord x (simsStoredCoefficientWord ord (simsCutCoefficient weight cut c)) =
      evalPowerWord x (simsStoredCoefficientWord ord c) := by
  rw [eval_simsStoredCoefficientWord, eval_simsStoredCoefficientWord]
  rw [evalPowerWord, evalPowerWord, List.map_map, List.map_map]
  apply congrArg List.prod
  apply congrArg (fun f : Fin n → G => ord.map f)
  funext a
  by_cases ha : weight a < cut
  · simp only [Function.comp_apply, simsCutCoefficient, ite_eq_left ha]
  · simp only [Function.comp_apply, simsCutCoefficient, ite_eq_right ha, hkill a (Nat.le_of_not_gt ha), one_pow]

/-- Two bracket coefficients with matching earlier excess have the same
cut word. A bracket has no digit below the sum of its input weights. -/
theorem simsCutCoefficient_eq_of_lowerExcess {n ρ ξ cut : ℕ} (weight : Fin n → ℕ)
    (hcut : cut ≤ ρ + ξ) (c₀ c₁ : Fin n → ℕ)
    (hzero : ∀ a, weight a < ρ → c₀ a = 0 ∧ c₁ a = 0)
    (hprior : ∀ a, ρ ≤ weight a → weight a - ρ < ξ → c₀ a = c₁ a) :
    simsCutCoefficient weight cut c₀ = simsCutCoefficient weight cut c₁ := by
  funext a
  by_cases ha : weight a < cut
  · rw [simsCutCoefficient, simsCutCoefficient, ite_eq_left ha, ite_eq_left ha]
    by_cases hb : weight a < ρ
    · exact (hzero a hb).1.trans (hzero a hb).2.symm
    · exact hprior a (Nat.le_of_not_gt hb) (by omega)
  · simp only [simsCutCoefficient, ite_eq_right ha]

/-- A raw recorded word projects to the cut of its coefficient word. -/
theorem simsMap_evalStoredWord_cut {n : ℕ} (q : G →* Q) (x : Fin n → G)
    (weight : Fin n → ℕ) (cut : ℕ) (hkill : ∀ a, cut ≤ weight a → q (x a) = 1)
    (ord : List (Fin n)) (c : Fin n → ℕ) :
    q (evalPowerWord x (simsStoredCoefficientWord ord c)) =
      evalPowerWord (q ∘ x) (simsStoredCoefficientWord ord (simsCutCoefficient weight cut c)) := by
  rw [map_evalPowerWord]
  exact (eval_simsStoredCoefficientWord_cut (q ∘ x) weight cut hkill ord c).symm

/-- Projected evaluations of two stored bracket words use one common word. -/
theorem simsProjectedBracketWord_of_lowerExcess {n ρ ξ cut : ℕ}
    (q : G →* Q) (p : H →* R) (x : Fin n → G) (y : Fin n → H)
    (weight : Fin n → ℕ) (hcut : cut ≤ ρ + ξ)
    (hkx : ∀ a, cut ≤ weight a → q (x a) = 1)
    (hky : ∀ a, cut ≤ weight a → p (y a) = 1)
    (ord : List (Fin n)) (c₀ c₁ : Fin n → ℕ)
    (hzero : ∀ a, weight a < ρ → c₀ a = 0 ∧ c₁ a = 0)
    (hprior : ∀ a, ρ ≤ weight a → weight a - ρ < ξ → c₀ a = c₁ a) :
    let w := simsStoredCoefficientWord ord (simsCutCoefficient weight cut c₀)
    q (evalPowerWord x (simsStoredCoefficientWord ord c₀)) = evalPowerWord (q ∘ x) w ∧
      p (evalPowerWord y (simsStoredCoefficientWord ord c₁)) = evalPowerWord (p ∘ y) w := by
  have he := simsCutCoefficient_eq_of_lowerExcess weight hcut c₀ c₁ hzero hprior
  refine ⟨simsMap_evalStoredWord_cut q x weight cut hkx ord c₀, ?_⟩
  simpa only [← he] using simsMap_evalStoredWord_cut p y weight cut hky ord c₁

private theorem simsMap_inverseFirstCommutator (q : G →* Q) (a b : G) :
    q (inverseFirstCommutator a b) = inverseFirstCommutator (q a) (q b) := by
  simp only [inverseFirstCommutator, map_commutatorElement, map_inv]

/-- The common cut word evaluates to the two actual projected brackets. -/
theorem simsProjectedInverseFirstBracket_of_lowerExcess {n ρ ξ cut : ℕ}
    (q : G →* Q) (p : H →* R) (x : Fin n → G) (y : Fin n → H)
    (a b : G) (a' b' : H) (weight : Fin n → ℕ) (hcut : cut ≤ ρ + ξ)
    (hkx : ∀ j, cut ≤ weight j → q (x j) = 1)
    (hky : ∀ j, cut ≤ weight j → p (y j) = 1)
    (ord : List (Fin n)) (c₀ c₁ : Fin n → ℕ)
    (h₀ : inverseFirstCommutator a b = evalPowerWord x (simsStoredCoefficientWord ord c₀))
    (h₁ : inverseFirstCommutator a' b' = evalPowerWord y (simsStoredCoefficientWord ord c₁))
    (hzero : ∀ j, weight j < ρ → c₀ j = 0 ∧ c₁ j = 0)
    (hprior : ∀ j, ρ ≤ weight j → weight j - ρ < ξ → c₀ j = c₁ j) :
    let w := simsStoredCoefficientWord ord (simsCutCoefficient weight cut c₀)
    q (inverseFirstCommutator a b) = evalPowerWord (q ∘ x) w ∧
      p (inverseFirstCommutator a' b') = evalPowerWord (p ∘ y) w := by
  simpa only [h₀, h₁] using
    simsProjectedBracketWord_of_lowerExcess q p x y weight hcut hkx hky ord c₀ c₁ hzero hprior

/-- A projected commutator equality in the ambient quotient is also the
recorded conjugation word in its actual normal strip. -/
theorem simsProjectedStripConjugation_eq_of_bracketWord {n : ℕ} {S : Subgroup Q} [S.Normal]
    (q : G →* Q) (x : Fin n → G) (xs : Fin n → S) (hx : ∀ j, (xs j : Q) = q (x j))
    (g : G) (a : Fin n) (w : List (Fin n × ℕ))
    (hw : q (inverseFirstCommutator (x a) g) = evalPowerWord (q ∘ x) w) :
    inverseFirstStripCommutator (q g) (xs a) = evalPowerWord xs w := by
  apply Subtype.ext
  change (inverseFirstStripCommutator (q g) (xs a) : Q) = S.subtype (evalPowerWord xs w)
  rw [coe_inverseFirstStripCommutator, hx, ← simsMap_inverseFirstCommutator, hw, map_evalPowerWord]
  rw [show S.subtype ∘ xs = q ∘ x from funext hx]

private theorem simsProjectedPowerWord {n cut : ℕ} (q : G →* Q) (x : Fin n → G)
    (weight : Fin n → ℕ) (hk : ∀ a, cut ≤ weight a → q (x a) = 1)
    (r raw : Fin n → ℕ) (hkeep : ∀ a, weight a < cut → r a = raw a)
    (ord : List (Fin n)) (power : Fin n → Fin n → ℕ)
    (hp : ∀ a, x a ^ raw a = evalPowerWord x (simsStoredCoefficientWord ord (power a)))
    (a : Fin n) : (q (x a)) ^ r a =
      evalPowerWord (q ∘ x) (simsStoredCoefficientWord ord (simsCutCoefficient weight cut (power a))) := by
  have he : (q (x a)) ^ r a = (q (x a)) ^ raw a := by
    by_cases ha : weight a < cut
    · rw [hkeep a ha]
    · simp only [hk a (Nat.le_of_not_gt ha), one_pow]
  rw [he, ← map_pow, hp a]
  exact simsMap_evalStoredWord_cut q x weight cut hk ord (power a)

/-- Common actual power words, common earlier bracket digits, and exact
projected relative indices determine the marked quotient comparison.
The cut may retain one more weight than the matched strip cut. -/
theorem exists_simsProjectedMarkedEquiv_of_storedWords [Finite Q] [Finite R] {n k ξ cut : ℕ}
    (hk : 0 < k) (hcut : cut ≤ k + ξ + 1) (weight : Fin n → ℕ) (horder : Antitone weight)
    (hweight : ∀ a, k ≤ weight a) (q : G →* Q) (p : H →* R)
    (x : Fin n → G) (y : Fin n → H)
    (hkx : ∀ a, cut ≤ weight a → q (x a) = 1)
    (hky : ∀ a, cut ≤ weight a → p (y a) = 1)
    (hx : closure (Set.range (q ∘ x)) = ⊤) (hy : closure (Set.range (p ∘ y)) = ⊤)
    (r raw₀ raw₁ : Fin n → ℕ) (hr : ∀ a, 0 < r a)
    (hkeep : ∀ a, weight a < cut → r a = raw₀ a ∧ r a = raw₁ a)
    (hrx : ∀ a, (generatorPrefix (q ∘ x) a.val).relIndex
      (generatorPrefix (q ∘ x) (a.val + 1)) = r a)
    (hry : ∀ a, (generatorPrefix (p ∘ y) a.val).relIndex
      (generatorPrefix (p ∘ y) (a.val + 1)) = r a)
    (ord : List (Fin n)) (power : Fin n → Fin n → ℕ)
    (hpowersupport : ∀ a b, power a b ≠ 0 → b < a)
    (hp₀ : ∀ a, x a ^ raw₀ a = evalPowerWord x (simsStoredCoefficientWord ord (power a)))
    (hp₁ : ∀ a, y a ^ raw₁ a = evalPowerWord y (simsStoredCoefficientWord ord (power a)))
    (comm₀ comm₁ : Fin n → Fin n → Fin n → ℕ)
    (hc₀ : ∀ a b, a < b → inverseFirstCommutator (x a) (x b) =
      evalPowerWord x (simsStoredCoefficientWord ord (comm₀ a b)))
    (hc₁ : ∀ a b, a < b → inverseFirstCommutator (y a) (y b) =
      evalPowerWord y (simsStoredCoefficientWord ord (comm₁ a b)))
    (hzero : ∀ a b c, weight c < weight a + weight b → comm₀ a b c = 0 ∧ comm₁ a b c = 0)
    (hprior : ∀ a b, a < b → ∀ c, weight a + weight b ≤ weight c →
      weight c - (weight a + weight b) < ξ → comm₀ a b c = comm₁ a b c) :
    ∃ e : Q ≃* R, ∀ a, e (q (x a)) = p (y a) := by
  let stored (c : Fin n → ℕ) := simsStoredCoefficientWord ord (simsCutCoefficient weight cut c)
  have hnonzero {c : Fin n → ℕ} {v : Fin n × ℕ} (hv : v ∈ stored c) : c v.1 ≠ 0 := by
    have h := (mem_simsStoredCoefficientWord hv).2
    intro hz
    exact h (by simp [simsCutCoefficient, hz])
  let c : RelativeTriangularWords n :=
    { power := fun a => stored (power a)
      commutator := fun a b => stored (comm₀ a b)
      power_support := fun a v hv => hpowersupport a v.1 (hnonzero hv)
      commutator_support := fun a b _ v hv => by
        by_contra hn
        have hle : b ≤ v.1 := Nat.le_of_not_gt hn
        have hwb := horder hle
        have hw := hweight a
        exact hnonzero hv (hzero a b v.1 (by omega)).1 }
  have hwords (a b : Fin n) (hab : a < b) := by
    have hcut' : cut ≤ weight a + weight b + ξ := by
      have ha := hweight a
      have hb := hweight b
      omega
    exact simsProjectedBracketWord_of_lowerExcess q p x y weight hcut' hkx hky ord
      (comm₀ a b) (comm₁ a b) (hzero a b) (hprior a b hab)
  refine exists_markedMulEquiv_of_relativeWords c r hr (q ∘ x) (p ∘ y) hx hy
    (card_eq_prod_of_generatorPrefix_relIndex _ r hx hrx)
    (card_eq_prod_of_generatorPrefix_relIndex _ r hy hry) ?_ ?_
  · refine ⟨simsProjectedPowerWord q x weight hkx r raw₀ (fun a ha => (hkeep a ha).1) ord power hp₀, ?_⟩
    intro a b hab
    change inverseFirstCommutator (q (x a)) (q (x b)) = evalPowerWord (q ∘ x) (stored (comm₀ a b))
    rw [← simsMap_inverseFirstCommutator, hc₀ a b hab]
    exact (hwords a b hab).1
  · refine ⟨simsProjectedPowerWord p y weight hky r raw₁ (fun a ha => (hkeep a ha).2) ord power hp₁, ?_⟩
    intro a b hab
    change inverseFirstCommutator (p (y a)) (p (y b)) = evalPowerWord (p ∘ y) (stored (comm₀ a b))
    rw [← simsMap_inverseFirstCommutator, hc₁ a b hab]
    exact (hwords a b hab).2

end Erdos1160.Higman
