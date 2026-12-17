module

public import Erdos1160.HigmanSimsStoredChartWeightAttachment

meta import Lean.Elab.Tactic.Omega

/-!
# Matched-pair commutators from stored bracket coefficients
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation
open scoped commutatorElement

variable {G H Q R : Type*} [Group G] [Group H] [Group Q] [Group R]

/-- An actual bracket row on each side, with no digits below the bracket
weight and matching recorded coefficients at smaller excess. -/
structure SimsStoredBracketRow {n : ℕ} (x : Fin n → G) (y : Fin n → H)
    (weight : Fin n → ℕ) (ord : List (Fin n)) (ρ ξ : ℕ) (a b : G × H) where
  coeff₀ : Fin n → ℕ
  coeff₁ : Fin n → ℕ
  realizes₀ : inverseFirstCommutator a.1 b.1 = evalPowerWord x (simsStoredCoefficientWord ord coeff₀)
  realizes₁ : inverseFirstCommutator a.2 b.2 = evalPowerWord y (simsStoredCoefficientWord ord coeff₁)
  below : ∀ j, weight j < ρ → coeff₀ j = 0 ∧ coeff₁ j = 0
  prefix_eq : ∀ j, ρ ≤ weight j → weight j - ρ < ξ → coeff₀ j = coeff₁ j

/-- Written word obtained by dropping the digits of marks killed at the cut. -/
def SimsStoredBracketRow.cutWord {n ρ ξ : ℕ} {x : Fin n → G} {y : Fin n → H}
    {weight : Fin n → ℕ} {ord : List (Fin n)} {a b : G × H}
    (r : SimsStoredBracketRow x y weight ord ρ ξ a b) (cut : ℕ) : List (Fin n × ℕ) :=
  simsStoredCoefficientWord ord (simsCutCoefficient weight cut r.coeff₀)

/-- Both actual bracket words project to the same cut word if the cut is
within the known excess range. -/
theorem SimsStoredBracketRow.projected {n ρ ξ cut : ℕ} {x : Fin n → G} {y : Fin n → H}
    {weight : Fin n → ℕ} {ord : List (Fin n)} {a b : G × H}
    (r : SimsStoredBracketRow x y weight ord ρ ξ a b) (q : G →* Q) (p : H →* R)
    (hcut : cut ≤ ρ + ξ) (hkx : ∀ j, cut ≤ weight j → q (x j) = 1)
    (hky : ∀ j, cut ≤ weight j → p (y j) = 1) :
    q (inverseFirstCommutator a.1 b.1) = evalPowerWord (q ∘ x) (r.cutWord cut) ∧
      p (inverseFirstCommutator a.2 b.2) = evalPowerWord (p ∘ y) (r.cutWord cut) :=
  simsProjectedInverseFirstBracket_of_lowerExcess q p x y a.1 b.1 a.2 b.2 weight hcut hkx hky ord
    r.coeff₀ r.coeff₁ r.realizes₀ r.realizes₁ r.below r.prefix_eq

/-- The zero row realizes the bracket of a marked element with itself. -/
def SimsStoredBracketRow.diagonal {n ξ : ℕ} (x : Fin n → G) (y : Fin n → H)
    (weight : Fin n → ℕ) (ord : List (Fin n)) (ρ : ℕ) (a : G × H) :
    SimsStoredBracketRow x y weight ord ρ ξ a a where
  coeff₀ := fun _ => 0
  coeff₁ := fun _ => 0
  realizes₀ := by simp [inverseFirstCommutator, evalPowerWord, simsStoredCoefficientWord]
  realizes₁ := by simp [inverseFirstCommutator, evalPowerWord, simsStoredCoefficientWord]
  below := fun _ _ => ⟨rfl, rfl⟩
  prefix_eq := fun _ _ _ => rfl

/-- The forward or reversed triangular row for a pair of actual marks. -/
abbrev SimsStoredBracketRowInEitherOrder {n : ℕ} (x : Fin n → G) (y : Fin n → H)
    (weight : Fin n → ℕ) (ord : List (Fin n)) (ρ ξ : ℕ) (a b : G × H) :=
  SimsStoredBracketRow x y weight ord ρ ξ a b ⊕ SimsStoredBracketRow x y weight ord ρ ξ b a

/-- A triangular table supplies every directed pair using the original row,
its reverse, or the zero diagonal. -/
def simsStoredBracketRows_of_triangular {n ξ : ℕ} (X : Fin n → G) (Y : Fin n → H)
    (weight : Fin n → ℕ) (ord : List (Fin n))
    (triangular : ∀ a b, a < b → SimsStoredBracketRow X Y weight ord (weight a + weight b) ξ
      (X a, Y a) (X b, Y b)) (a b : Fin n) :
    SimsStoredBracketRowInEitherOrder X Y weight ord (weight a + weight b) ξ (X a, Y a) (X b, Y b) := by
  by_cases hab : a < b
  · exact Sum.inl (triangular a b hab)
  · by_cases hba : b < a
    · apply Sum.inr
      rw [Nat.add_comm (weight a) (weight b)]
      exact triangular b a hba
    · have h : a = b := le_antisymm (le_of_not_gt hba) (le_of_not_gt hab)
      subst b
      exact Sum.inl (SimsStoredBracketRow.diagonal X Y weight ord (weight a + weight a) (X a, Y a))

private def simsInversePowerWord {n : ℕ} (m : ℕ) (w : List (Fin n × ℕ)) : List (Fin n × ℕ) :=
  w.reverse.map fun a => (a.1, a.2 * m)

private theorem simsEvalInversePowerWord {n : ℕ} (x : Fin n → G) (m : ℕ)
    (hm : ∀ g : G, g ^ (m + 1) = 1) (w : List (Fin n × ℕ)) :
    evalPowerWord x (simsInversePowerWord m w) = (evalPowerWord x w)⁻¹ := by
  simp only [simsInversePowerWord, evalPowerWord, List.prod_inv_reverse, List.map_map, ← List.map_reverse]
  apply congrArg List.prod
  apply congrArg (fun f : Fin n × ℕ → G => w.reverse.map f)
  funext a
  change x a.1 ^ (a.2 * m) = (x a.1 ^ a.2)⁻¹
  rw [pow_mul]
  exact eq_inv_of_mul_eq_one_left ((pow_succ (x a.1 ^ a.2) m).symm.trans (hm _))

/-- The opposite orientation also has a common projected word. Inverting
uses one common period for the two finite quotient groups. -/
theorem SimsStoredBracketRowInEitherOrder.projected [Finite Q] [Finite R]
    {n ρ ξ cut : ℕ} {x : Fin n → G} {y : Fin n → H}
    {weight : Fin n → ℕ} {ord : List (Fin n)} {a b : G × H}
    (r : SimsStoredBracketRowInEitherOrder x y weight ord ρ ξ a b) (q : G →* Q) (p : H →* R)
    (hcut : cut ≤ ρ + ξ) (hkx : ∀ j, cut ≤ weight j → q (x j) = 1)
    (hky : ∀ j, cut ≤ weight j → p (y j) = 1) :
    ∃ w : List (Fin n × ℕ), q (inverseFirstCommutator a.1 b.1) = evalPowerWord (q ∘ x) w ∧
      p (inverseFirstCommutator a.2 b.2) = evalPowerWord (p ∘ y) w := by
  cases r with
  | inl direct => exact ⟨direct.cutWord cut, direct.projected q p hcut hkx hky⟩
  | inr opposite =>
    let m := Nat.card Q * Nat.card R - 1
    have hm : m + 1 = Nat.card Q * Nat.card R :=
      Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos Nat.card_pos Nat.card_pos))
    have hQ (g : Q) : g ^ (m + 1) = 1 := by
      rw [hm, pow_mul, pow_card_eq_one', one_pow]
    have hR (g : R) : g ^ (m + 1) = 1 := by
      rw [hm, Nat.mul_comm, pow_mul, pow_card_eq_one', one_pow]
    have hw := opposite.projected q p hcut hkx hky
    refine ⟨simsInversePowerWord m (opposite.cutWord cut), ?_, ?_⟩
    · rw [simsEvalInversePowerWord (q ∘ x) m hQ, ← hw.1, ← map_inv]
      simp only [inverseFirstCommutator, commutatorElement_inv]
    · rw [simsEvalInversePowerWord (p ∘ y) m hR, ← hw.2, ← map_inv]
      simp only [inverseFirstCommutator, commutatorElement_inv]

/-- Actual generating tuples at the three weights and stored bracket rows
suffice for the matched-pair commutator inclusion. Conjugation words and
bracket words at the target cut are derived from the recorded prefix. -/
theorem simsWeightMatchedPairs_commutator_le_of_storedRows [Finite G] [Finite H] {I J : Type*} {i j ξ n : ℕ}
    (hi : 0 < i) (hj : 0 < j)
    (eᵢ : simsWeightStrip G i (i + ξ) ≃* simsWeightStrip H i (i + ξ))
    (eⱼ : simsWeightStrip G j (j + ξ) ≃* simsWeightStrip H j (j + ξ))
    (e : simsWeightStrip G (i + j) (i + j + ξ) ≃* simsWeightStrip H (i + j) (i + j + ξ))
    (xᵢ : I → simsWeightSubgroup G i) (yᵢ : I → simsWeightSubgroup H i)
    (xⱼ : J → simsWeightSubgroup G j) (yⱼ : J → simsWeightSubgroup H j)
    (x : Fin n → simsWeightSubgroup G (i + j)) (y : Fin n → simsWeightSubgroup H (i + j))
    (hgenᵢ : closure (Set.range xᵢ) = ⊤) (hgenⱼ : closure (Set.range xⱼ) = ⊤)
    (hgen : closure (Set.range x) = ⊤)
    (heᵢ : ∀ a, eᵢ (simsWeightStripMap G i (i + ξ) (xᵢ a)) = simsWeightStripMap H i (i + ξ) (yᵢ a))
    (heⱼ : ∀ a, eⱼ (simsWeightStripMap G j (j + ξ) (xⱼ a)) = simsWeightStripMap H j (j + ξ) (yⱼ a))
    (he : ∀ a, e (simsWeightStripMap G (i + j) (i + j + ξ) (x a)) =
      simsWeightStripMap H (i + j) (i + j + ξ) (y a))
    (weightᵢ : I → ℕ) (weightⱼ : J → ℕ) (weight : Fin n → ℕ) (ord : List (Fin n))
    (hweightᵢ : ∀ a, i ≤ weightᵢ a) (hweightⱼ : ∀ a, j ≤ weightⱼ a)
    (hweight : ∀ a, i + j ≤ weight a)
    (hweight₀ : ∀ a, (x a : G) ∈ simsWeightSubgroup G (weight a))
    (hweight₁ : ∀ a, (y a : H) ∈ simsWeightSubgroup H (weight a))
    (conjᵢ : ∀ a b, SimsStoredBracketRowInEitherOrder (fun l => (x l : G)) (fun l => (y l : H)) weight ord
      (weight b + weightᵢ a) ξ ((x b : G), (y b : H)) ((xᵢ a : G), (yᵢ a : H)))
    (conjⱼ : ∀ a b, SimsStoredBracketRowInEitherOrder (fun l => (x l : G)) (fun l => (y l : H)) weight ord
      (weight b + weightⱼ a) ξ ((x b : G), (y b : H)) ((xⱼ a : G), (yⱼ a : H)))
    (bracket : ∀ a b, SimsStoredBracketRowInEitherOrder (fun l => (x l : G)) (fun l => (y l : H)) weight ord
      (weightᵢ a + weightⱼ b) ξ ((xᵢ a : G), (yᵢ a : H)) ((xⱼ b : G), (yⱼ b : H))) :
    ⁅simsWeightMatchedPairs eᵢ, simsWeightMatchedPairs eⱼ⁆ ≤ simsWeightMatchedPairs e := by
  classical
  let cut := i + j + ξ
  let q := simsWeightProjection G cut
  let p := simsWeightProjection H cut
  let X (a : Fin n) : G := x a
  let Y (a : Fin n) : H := y a
  let xp := simsWeightStripMap G (i + j) cut ∘ x
  let yp := simsWeightStripMap H (i + j) cut ∘ y
  let s := Set.range fun a => ((xᵢ a : G), (yᵢ a : H))
  let t := Set.range fun a => ((xⱼ a : G), (yⱼ a : H))
  obtain ⟨hs, hsg⟩ := simsMatchedPairs_mark_inputs (q := simsWeightProjection G (i + ξ))
    (p := simsWeightProjection H (i + ξ)) (e := eᵢ) xᵢ yᵢ hgenᵢ heᵢ
  obtain ⟨ht, htg⟩ := simsMatchedPairs_mark_inputs (q := simsWeightProjection G (j + ξ))
    (p := simsWeightProjection H (j + ξ)) (e := eⱼ) xⱼ yⱼ hgenⱼ heⱼ
  have hx : closure (Set.range xp) = ⊤ := by
    change closure (Set.range (simsWeightStripMap G (i + j) cut ∘ x)) = ⊤
    rw [Set.range_comp, ← MonoidHom.map_closure, hgen, Subgroup.map_top_of_surjective _
      (simsWeightStripMap_surjective G (i + j) cut)]
  have hqx : ∀ a, cut ≤ weight a → q (X a) = 1 := fun a ha =>
    (QuotientGroup.eq_one_iff (X a)).mpr (simsWeightSubgroup_antitone ha (hweight₀ a))
  have hpy : ∀ a, cut ≤ weight a → p (Y a) = 1 := fun a ha =>
    (QuotientGroup.eq_one_iff (Y a)).mpr (simsWeightSubgroup_antitone ha (hweight₁ a))
  have hxw (w : List (Fin n × ℕ)) :
      evalPowerWord (q ∘ X) w = (simsWeightStrip G (i + j) cut).subtype (evalPowerWord xp w) :=
    (map_evalPowerWord (simsWeightStrip G (i + j) cut).subtype xp w).symm
  have hyw (w : List (Fin n × ℕ)) :
      evalPowerWord (p ∘ Y) w = (simsWeightStrip H (i + j) cut).subtype (evalPowerWord yp w) :=
    (map_evalPowerWord (simsWeightStrip H (i + j) cut).subtype yp w).symm
  have projConj (z : G × H) (b : Fin n) {ρ : ℕ} (hc : cut ≤ ρ + ξ)
      (r : SimsStoredBracketRowInEitherOrder X Y weight ord ρ ξ (X b, Y b) z) :
      ∃ w : List (Fin n × ℕ),
        inverseFirstStripCommutator (q z.1) (xp b) = evalPowerWord xp w ∧
        inverseFirstStripCommutator (p z.2) (yp b) = evalPowerWord yp w := by
    obtain ⟨w, hw⟩ := r.projected q p hc hqx hpy
    exact ⟨w,
      simsProjectedStripConjugation_eq_of_bracketWord q X xp (fun _ => rfl) z.1 b _ hw.1,
      simsProjectedStripConjugation_eq_of_bracketWord p Y yp (fun _ => rfl) z.2 b _ hw.2⟩
  have hconj (z : G × H) (hz : z ∈ s ∪ t) (b : Fin n) :
      ∃ w : List (Fin n × ℕ),
        inverseFirstStripCommutator (q z.1) (xp b) = evalPowerWord xp w ∧
        inverseFirstStripCommutator (p z.2) (yp b) = evalPowerWord yp w := by
    rcases hz with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · refine projConj _ b ?_ (conjᵢ a b)
      have h₀ := hweightᵢ a
      have h₁ := hweight b
      change i + j + ξ ≤ weight b + weightᵢ a + ξ
      omega
    · refine projConj _ b ?_ (conjⱼ a b)
      have h₀ := hweightⱼ a
      have h₁ := hweight b
      change i + j + ξ ≤ weight b + weightⱼ a + ξ
      omega
  have hbracket (a b : G × H) (ha : a ∈ s) (hb : b ∈ t) :
      ∃ w : List (Fin n × ℕ),
        q (inverseFirstCommutator a.1 b.1) = (simsWeightStrip G (i + j) cut).subtype (evalPowerWord xp w) ∧
        p (inverseFirstCommutator a.2 b.2) = (simsWeightStrip H (i + j) cut).subtype (evalPowerWord yp w) := by
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    have hc : cut ≤ weightᵢ a + weightⱼ b + ξ := by
      have h₀ := hweightᵢ a
      have h₁ := hweightⱼ b
      change i + j + ξ ≤ weightᵢ a + weightⱼ b + ξ
      omega
    let r := bracket a b
    obtain ⟨w, hw⟩ := r.projected q p hc hqx hpy
    exact ⟨w, hw.1.trans (hxw _), hw.2.trans (hyw _)⟩
  let conjWord (z : G × H) (b : Fin n) :=
    if h : z ∈ s ∪ t then Classical.choose (hconj z h b) else []
  let bracketWord (a b : G × H) :=
    if h : a ∈ s ∧ b ∈ t then Classical.choose (hbracket a b h.1 h.2) else []
  refine simsWeightMatchedPairs_commutator_le_of_words hi hj eᵢ eⱼ e s t hs ht hsg htg xp yp hx he
    conjWord ?_ ?_ bracketWord ?_ ?_
  · intro z hz b
    simpa only [conjWord, dite_eq_left hz] using (Classical.choose_spec (hconj z hz b)).1
  · intro z hz b
    simpa only [conjWord, dite_eq_left hz] using (Classical.choose_spec (hconj z hz b)).2
  · intro a ha b hb
    change q (inverseFirstCommutator a.1 b.1) =
      (simsWeightStrip G (i + j) cut).subtype (evalPowerWord xp (bracketWord a b))
    simpa only [bracketWord, dite_eq_left (And.intro ha hb)] using
      (Classical.choose_spec (hbracket a b ha hb)).1
  · intro a ha b hb
    change p (inverseFirstCommutator a.2 b.2) =
      (simsWeightStrip H (i + j) cut).subtype (evalPowerWord yp (bracketWord a b))
    simpa only [bracketWord, dite_eq_left (And.intro ha hb)] using
      (Classical.choose_spec (hbracket a b ha hb)).2

end Erdos1160.Higman
