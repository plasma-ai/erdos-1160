module

public import Erdos1160.HigmanSimsPowerLayerCount
public import Erdos1160.HigmanSimsPrescribedNumerics

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Fixed-profile encoding of all stored power rows
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {n c : ℕ} {L : SimsWeightChartLayout n 1}

/-- A stored power array with the normalized radix bounds, triangular
support, and even coefficients within each layer. -/
abbrev SimsBoundedPowerArray (L : SimsWeightChartLayout n 1)
    (e : ∀ j, Fin (L.layerSize j) → ℕ) :=
  {x : Fin n → Fin n → ℕ //
    (∀ p j q, x p (L.locate j q) < 2 ^ e j q) ∧
    (∀ p a, x p a ≠ 0 → a < p) ∧
    (∀ j p q, Even (x (L.locate j p) (L.locate j q)))}

/-- One fixed-profile alphabet for every positive weight through the cutoff. -/
abbrev SimsPowerArrayAlphabet (L : SimsWeightChartLayout n 1)
    (e : ∀ j, Fin (L.layerSize j) → ℕ) (c : ℕ) :=
  (j : Finset.Icc 1 c) → SimsPowerLayerAlphabet L e j.val c

/-- The product of layer codes determines the entire stored power array. -/
def simsPowerArraysEmbedding (e : ∀ j, Fin (L.layerSize j) → ℕ) (hc : ∀ a, L.weight a ≤ c) :
    SimsBoundedPowerArray L e ↪ SimsPowerArrayAlphabet L e c := by
  let rows (j : Finset.Icc 1 c) (x : SimsBoundedPowerArray L e) (p : Fin (L.layerSize j.val)) (a : Fin n) :=
    x.val (L.locate j.val p) a
  let layer (j : Finset.Icc 1 c) : Set.range (rows j) ↪ SimsPowerLayerAlphabet L e j.val c :=
    simsPowerLayerArraysEmbedding e hc (Set.range (rows j))
      (by
        rintro ⟨_, x, rfl⟩ p k q
        exact x.property.1 (L.locate j.val p) k q)
      (by
        rintro ⟨_, x, rfl⟩ p a ha
        exact x.property.2.1 (L.locate j.val p) a ha)
      (by
        rintro ⟨_, x, rfl⟩ p q
        exact x.property.2.2 j.val p q)
  refine ⟨fun x j => layer j ⟨rows j x, ⟨x, rfl⟩⟩, ?_⟩
  intro x y hxy
  apply Subtype.ext
  funext p a
  let j : Finset.Icc 1 c := ⟨L.weight p, Finset.mem_Icc.mpr ⟨L.min_weight p, hc p⟩⟩
  obtain ⟨q, hq⟩ := L.locate_cover p
  have hrows := (layer j).injective (congrFun hxy j)
  have h := congrArg (fun z : Set.range (rows j) => z.val q a) hrows
  change x.val (L.locate (L.weight p) q) a = y.val (L.locate (L.weight p) q) a at h
  rwa [hq] at h

instance (e : ∀ j, Fin (L.layerSize j) → ℕ) : Finite (SimsBoundedPowerArray L e) :=
  let encode := simsPowerArraysEmbedding e (fun a => Finset.le_sup (f := L.weight) (Finset.mem_univ a))
  Finite.of_injective encode encode.injective

/-- Sum the exact heavier and same-layer costs over the recorded layers. -/
def simsPowerArrayExponent (L : SimsWeightChartLayout n 1)
    (e : ∀ j, Fin (L.layerSize j) → ℕ) (c : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 c,
    (L.layerSize i * (∑ j ∈ Finset.Ioc i c, ∑ q, e j q) +
      ∑ q : Fin (L.layerSize i), (L.layerSize i - 1 - q.val) * (e i q - 1))

/-- The independent fixed-layer costs add in the exponent of the product. -/
theorem card_simsPowerArrayAlphabet (e : ∀ j, Fin (L.layerSize j) → ℕ)
    (hpos : ∀ i q, 0 < e i q) :
    Nat.card (SimsPowerArrayAlphabet L e c) = 2 ^ simsPowerArrayExponent L e c := by
  classical
  let cost (i : ℕ) := L.layerSize i * (∑ j ∈ Finset.Ioc i c, ∑ q, e j q) +
    ∑ q : Fin (L.layerSize i), (L.layerSize i - 1 - q.val) * (e i q - 1)
  change _ = 2 ^ (∑ i ∈ Finset.Icc 1 c, cost i)
  rw [Nat.card_pi]
  calc
    _ = ∏ i : Finset.Icc 1 c, 2 ^ cost i.val :=
      Finset.prod_congr rfl fun i _ => card_simsPowerLayerAlphabet e (hpos i.val)
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, Finset.sum_coe_sort]

variable {G : Type*} [Group G]

/-- A bounded actual chart enters the array type after fixing its ordered
radix exponents and supplying its same-layer parity. -/
def SimsStoredWeightChart.toBoundedPowerArray [Group.IsNilpotent G] {ord : List (Fin n)}
    (X : SimsStoredWeightChart G L ord)
    (e : ∀ j, Fin (L.layerSize j) → ℕ) (he : X.actual.radixExponent = e)
    (hbound : ∀ p a, X.power p a < X.actual.rawRadix a)
    (heven : ∀ j p q, Even (X.power (L.locate j p) (L.locate j q))) :
    SimsBoundedPowerArray L e :=
  ⟨X.power, fun p j q => by
    have hj : 1 ≤ j := (L.min_weight (L.locate j q)).trans_eq (L.locate_weight j q)
    rw [← he, ← X.actual.rawRadix_locate j hj q]
    exact hbound p (L.locate j q), X.power_support, heven⟩

/-- Each prescribed chart has the required parity from its own Frattini bases. -/
def SimsPrescribedChart.toBoundedPowerArray [Finite G] {S : SimsPrescribedFirstSecond G}
    (C : SimsPrescribedChart S) (hG : IsPGroup 2 G)
    (e : ∀ j, Fin (C.layout.layerSize j) → ℕ) (he : C.chart.actual.radixExponent = e) :
    SimsBoundedPowerArray C.layout e := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent G := hG.isNilpotent
  refine C.chart.toBoundedPowerArray e he C.bounded_power ?_
  intro j p q
  have hj : 0 < j := (C.layout.min_weight (C.layout.locate j p)).trans_eq (C.layout.locate_weight j p)
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  exact C.sameLayerPower_even hG i p q

end Erdos1160.Higman
