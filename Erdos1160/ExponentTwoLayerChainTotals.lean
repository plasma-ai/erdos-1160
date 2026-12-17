module

public import Erdos1160.ExponentTwoLayerChains
public import Mathlib.Combinatorics.Enumerative.Composition

import Mathlib.Tactic.Linarith

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G]

/-- The last subgroup of a chain of exponent-two layers. -/
def exponentTwoLayerChainLast : (rs : List ℕ) → (R : Subgroup G) →
    ExponentTwoLayerChains rs R → Subgroup G
  | [], R, _ => R
  | _ :: rs, _, ⟨N, c⟩ => exponentTwoLayerChainLast rs N.1.1 c

theorem exponentTwoLayerChainLast_le (rs : List ℕ) (R : Subgroup G)
    (c : ExponentTwoLayerChains rs R) : exponentTwoLayerChainLast rs R c ≤ R := by
  induction rs generalizing R with
  | nil => exact le_rfl
  | cons r rs ih =>
    obtain ⟨N, c⟩ := c
    exact (ih N.1.1 c).trans N.1.2.2

/-- The sum of the successive codimensions gives the relative index of the last subgroup. -/
theorem exponentTwoLayerChainLast_relIndex (rs : List ℕ) (R : Subgroup G)
    (c : ExponentTwoLayerChains rs R) : (exponentTwoLayerChainLast rs R c).relIndex R = 2 ^ rs.sum := by
  induction rs generalizing R with
  | nil => simp [exponentTwoLayerChainLast]
  | cons r rs ih =>
    obtain ⟨N, c⟩ := c
    let L := exponentTwoLayerChainLast rs N.1.1 c
    change L.relIndex R = 2 ^ (r + rs.sum)
    rw [← Subgroup.relIndex_mul_relIndex L N.1.1 R
      (exponentTwoLayerChainLast_le rs N.1.1 c) N.1.2.2, ih N.1.1 c, N.2, pow_add, mul_comm]

private theorem twice_exponentTwoLayerChainExponent_add_le (d : ℕ) (rs : List ℕ) (mu : ℕ) :
    2 * exponentTwoLayerChainExponent d rs mu + d * rs.sum ≤ 2 * mu * rs.sum + d * rs.sum ^ 2 := by
  induction rs generalizing mu with
  | nil => simp [exponentTwoLayerChainExponent]
  | cons r rs ih =>
    simp only [exponentTwoLayerChainExponent, List.sum_cons]
    have hstep : r * (mu - r) ≤ r * mu := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hr : r ≤ r ^ 2 := by
      cases r with
      | zero => simp
      | succ r => exact Nat.le_self_pow (by decide) _
    have hsq := Nat.mul_le_mul_left d hr
    have htail := ih (mu + r * d)
    nlinarith only [hstep, hsq, htail]

/-- A bound on the branching exponent in terms of the total codimension. -/
theorem exponentTwoLayerChainExponent_le (d : ℕ) (rs : List ℕ) (mu : ℕ) :
    exponentTwoLayerChainExponent d rs mu ≤ mu * rs.sum + d * (rs.sum ^ 2 - rs.sum) / 2 := by
  have ht := twice_exponentTwoLayerChainExponent_add_le d rs mu
  have hs : rs.sum ≤ rs.sum ^ 2 := by
    cases rs.sum with
    | zero => simp
    | succ s => exact Nat.le_self_pow (by decide) _
  have he : d * (rs.sum ^ 2 - rs.sum) + d * rs.sum = d * rs.sum ^ 2 := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hs]
  rw [Nat.mul_assoc] at ht
  omega

/-- All strictly descending chains with a given total codimension. -/
abbrev ExponentTwoLayerChainsOfTotal (R : Subgroup G) (t : ℕ) :=
  (c : Composition t) × ExponentTwoLayerChains c.blocks R

/-- Sum the branching bounds over all positive compositions of the total codimension. -/
theorem card_exponentTwoLayerChainsOfTotal_le [Group.FG G] {ι : Type*} [Finite ι] (x : ι → G)
    (hx : Subgroup.closure (Set.range x) = ⊤) (R : Subgroup G) [R.Normal] [R.FiniteIndex]
    (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G)) (mu : ℕ)
    (hmu : Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) ≤ mu) (t : ℕ) :
    Nat.card (ExponentTwoLayerChainsOfTotal R t) ≤
      2 ^ (t - 1) * (4 ^ t * 2 ^ (mu * t + Nat.card ι * (t ^ 2 - t) / 2)) := by
  classical
  let _ : ∀ c : Composition t, Finite (ExponentTwoLayerChains c.blocks R) :=
    fun c => finite_exponentTwoLayerChains c.blocks R
  let B := 4 ^ t * 2 ^ (mu * t + Nat.card ι * (t ^ 2 - t) / 2)
  have hb (c : Composition t) : Nat.card (ExponentTwoLayerChains c.blocks R) ≤ B := by
    apply (card_exponentTwoLayerChains_le x hx c.blocks R hPhi mu hmu).trans
    apply Nat.mul_le_mul
    · exact Nat.pow_le_pow_right (by decide) (c.blocks_length ▸ c.length_le)
    · apply Nat.pow_le_pow_right (by decide)
      simpa only [c.blocks_sum] using exponentTwoLayerChainExponent_le (Nat.card ι) c.blocks mu
  calc
    Nat.card (ExponentTwoLayerChainsOfTotal R t) =
        ∑ c : Composition t, Nat.card (ExponentTwoLayerChains c.blocks R) := Nat.card_sigma
    _ ≤ ∑ _c : Composition t, B := Finset.sum_le_sum fun c _ => hb c
    _ = _ := by simp [B, composition_card]

/-- Distinct last subgroups of strict chains with a fixed total codimension. -/
abbrev ExponentTwoLayerChainEndpoints (R : Subgroup G) (t : ℕ) :=
  Set.range (fun c : ExponentTwoLayerChainsOfTotal R t => exponentTwoLayerChainLast c.1.blocks R c.2)

/-- The bound for chains also bounds the number of their distinct last subgroups. -/
theorem card_exponentTwoLayerChainEndpoints_le [Group.FG G] {ι : Type*} [Finite ι] (x : ι → G)
    (hx : Subgroup.closure (Set.range x) = ⊤) (R : Subgroup G) [R.Normal] [R.FiniteIndex]
    (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G)) (mu : ℕ)
    (hmu : Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) ≤ mu) (t : ℕ) :
    Nat.card (ExponentTwoLayerChainEndpoints R t) ≤
      2 ^ (t - 1) * (4 ^ t * 2 ^ (mu * t + Nat.card ι * (t ^ 2 - t) / 2)) := by
  let _ : ∀ c : Composition t, Finite (ExponentTwoLayerChains c.blocks R) :=
    fun c => finite_exponentTwoLayerChains c.blocks R
  exact (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans
      (card_exponentTwoLayerChainsOfTotal_le x hx R hPhi mu hmu t)

end Erdos1160

/-- info: 'Erdos1160.card_exponentTwoLayerChainEndpoints_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1160.card_exponentTwoLayerChainEndpoints_le
