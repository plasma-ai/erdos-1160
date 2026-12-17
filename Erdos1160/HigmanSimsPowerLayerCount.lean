module

public import Erdos1160.HigmanSimsPowerRowParity
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Fixed-profile counts for the stored power rows of one layer
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

attribute [local instance] simsReadLayerCommGroup

variable {n i c : ℕ} {L : SimsWeightChartLayout n 1}

private theorem card_powerLaterPositions {r : ℕ} (q : Fin r) :
    Nat.card (Set.Ioi q) = r - 1 - q.val := by
  rw [Nat.card_eq_fintype_card, Fintype.card_Ioi, Fin.card_Ioi]

/-- Every strict pair of same-layer positions contributes one bit of saving. -/
theorem sum_simsPowerLaterPositions (r : ℕ) :
    (∑ q : Fin r, (r - 1 - q.val)) = r.choose 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun q : ℕ => r - 1 - q) r,
    Finset.sum_range_reflect (fun q : ℕ => q) r, Finset.sum_range_id, Nat.choose_two_right]

/-- The exact same-layer cost differs from the unrestricted cost by one
bit at each strictly earlier coefficient. -/
theorem simsPowerLayerParitySaving {r : ℕ} (e : Fin r → ℕ) (he : ∀ q, 0 < e q) :
    (∑ q : Fin r, (r - 1 - q.val) * (e q - 1)) + r.choose 2 =
      ∑ q : Fin r, (r - 1 - q.val) * e q := by
  rw [← sum_simsPowerLaterPositions, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  calc
    _ = (r - 1 - q.val) * (e q - 1 + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ = _ := congrArg ((r - 1 - q.val) * ·) (Nat.sub_add_cancel (he q))

private theorem powerSameLayerExponent_le {r : ℕ} (e : Fin r → ℕ) (he : ∀ q, 0 < e q) :
    (∑ q : Fin r, (r - 1 - q.val) * (e q - 1)) ≤ (r - 1) * ((∑ q : Fin r, e q) - r) := by
  have hs : (∑ q : Fin r, (e q - 1)) + r = ∑ q : Fin r, e q := by
    calc
      _ = ∑ q : Fin r, (e q - 1 + 1) := by rw [Finset.sum_add_distrib]; simp
      _ = _ := Finset.sum_congr rfl fun q _ => Nat.sub_add_cancel (he q)
  have hc : (∑ q : Fin r, e q) - r = ∑ q : Fin r, (e q - 1) := by
    rw [← hs, Nat.add_sub_cancel]
  rw [hc, Finset.mul_sum]
  exact Finset.sum_le_sum fun q _ => Nat.mul_le_mul_right (e q - 1) (Nat.sub_le (r - 1) q.val)

/-- The heavier digits have their full radix alphabet. For a same-layer
position only later rows can use its even digits. -/
abbrev SimsPowerLayerAlphabet (L : SimsWeightChartLayout n 1)
    (e : ∀ j, Fin (L.layerSize j) → ℕ) (i c : ℕ) :=
  ((p : Fin (L.layerSize i)) → (j : Finset.Ioc i c) → (q : Fin (L.layerSize j.val)) →
    Fin (2 ^ e j.val q)) ×
  ((q : Fin (L.layerSize i)) → Set.Ioi q → {a : Fin (2 ^ e i q) // Even a.val})

/-- The power alphabet has the exact product of the heavier radices and
the same-layer even-digit radices with their triangular multiplicities. -/
theorem card_simsPowerLayerAlphabet (e : ∀ j, Fin (L.layerSize j) → ℕ)
    (hpos : ∀ q, 0 < e i q) :
    Nat.card (SimsPowerLayerAlphabet L e i c) =
      2 ^ (L.layerSize i * (∑ j ∈ Finset.Ioc i c, ∑ q, e j q) +
        ∑ q : Fin (L.layerSize i), (L.layerSize i - 1 - q.val) * (e i q - 1)) := by
  classical
  have hcolumn (j : Finset.Ioc i c) :
      Nat.card ((q : Fin (L.layerSize j.val)) → Fin (2 ^ e j.val q)) = 2 ^ ∑ q, e j.val q := by
    rw [Nat.card_pi]
    simp only [Nat.card_fin, Finset.prod_pow_eq_pow_sum]
  have hrow : Nat.card ((j : Finset.Ioc i c) → (q : Fin (L.layerSize j.val)) → Fin (2 ^ e j.val q)) =
      2 ^ (∑ j ∈ Finset.Ioc i c, ∑ q, e j q) := by
    rw [Nat.card_pi]
    simp only [hcolumn, Finset.prod_pow_eq_pow_sum]
    exact congrArg (fun k : ℕ => 2 ^ k) (Finset.sum_coe_sort (Finset.Ioc i c) (fun j => ∑ q, e j q))
  have heven (q : Fin (L.layerSize i)) :
      Nat.card {a : Fin (2 ^ e i q) // Even a.val} = 2 ^ (e i q - 1) := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (hpos q).ne'
    rw [hr]
    exact card_simsEvenPowerDigits r
  have hsame (q : Fin (L.layerSize i)) :
      Nat.card (Set.Ioi q → {a : Fin (2 ^ e i q) // Even a.val}) =
        2 ^ ((L.layerSize i - 1 - q.val) * (e i q - 1)) := by
    rw [Nat.card_fun, heven, card_powerLaterPositions, ← pow_mul, Nat.mul_comm]
  unfold SimsPowerLayerAlphabet
  rw [Nat.card_prod, Nat.card_fun, hrow, Nat.card_fin, Nat.card_pi]
  simp only [hsame, Finset.prod_pow_eq_pow_sum, ← pow_mul, ← pow_add]
  rw [Nat.mul_comm (∑ j ∈ Finset.Ioc i c, ∑ q, e j q)]

/-- The eligible sites determine the full power array. Triangularity forces
every other coefficient to vanish. -/
def simsPowerLayerArraysEmbedding (e : ∀ j, Fin (L.layerSize j) → ℕ)
    (hc : ∀ a, L.weight a ≤ c)
    (M : Set (Fin (L.layerSize i) → Fin n → ℕ))
    (hbound : ∀ x : M, ∀ p j q, x.val p (L.locate j q) < 2 ^ e j q)
    (hsupport : ∀ x : M, ∀ p a, x.val p a ≠ 0 → a < L.locate i p)
    (heven : ∀ x : M, ∀ p q, Even (x.val p (L.locate i q))) :
    M ↪ SimsPowerLayerAlphabet L e i c where
  toFun x :=
    (fun p j q => ⟨x.val p (L.locate j.val q), hbound x p j.val q⟩,
      fun q p => ⟨⟨x.val p.val (L.locate i q), hbound x p.val i q⟩, heven x p.val q⟩)
  inj' := by
    intro x y hxy
    apply Subtype.ext
    funext p a
    by_cases ha : a < L.locate i p
    · have hw : i ≤ L.weight a := (L.locate_weight i p).symm.le.trans (L.antitone_weight ha.le)
      rcases lt_or_eq_of_le hw with hlt | heq
      · let j : Finset.Ioc i c := ⟨L.weight a, Finset.mem_Ioc.mpr ⟨hlt, hc a⟩⟩
        obtain ⟨q, hq⟩ := L.locate_cover a
        have h := congrArg (fun z : SimsPowerLayerAlphabet L e i c => (z.1 p j q).val) hxy
        change x.val p (L.locate (L.weight a) q) = y.val p (L.locate (L.weight a) q) at h
        rwa [hq] at h
      · obtain ⟨q, hq⟩ := L.locate_of_weight heq.symm
        have hqp : q < p := (L.locate i).lt_iff_lt.mp (hq.symm ▸ ha)
        have h := congrArg (fun z : SimsPowerLayerAlphabet L e i c => (z.2 q ⟨p, hqp⟩).val.val) hxy
        change x.val p (L.locate i q) = y.val p (L.locate i q) at h
        rwa [hq] at h
    · exact (not_ne_iff.mp fun hx => ha (hsupport x p a hx)).trans
        (not_ne_iff.mp fun hy => ha (hsupport y p a hy)).symm

/-- Bound the number of distinct power arrays by the fixed-layer alphabet. -/
theorem card_simsPowerLayerArrays_le (e : ∀ j, Fin (L.layerSize j) → ℕ)
    (hpos : ∀ q, 0 < e i q) (hc : ∀ a, L.weight a ≤ c)
    (M : Set (Fin (L.layerSize i) → Fin n → ℕ))
    (hbound : ∀ x : M, ∀ p j q, x.val p (L.locate j q) < 2 ^ e j q)
    (hsupport : ∀ x : M, ∀ p a, x.val p a ≠ 0 → a < L.locate i p)
    (heven : ∀ x : M, ∀ p q, Even (x.val p (L.locate i q))) :
    Nat.card M ≤ 2 ^ (L.layerSize i * (∑ j ∈ Finset.Ioc i c, ∑ q, e j q) +
      (L.layerSize i - 1) * ((∑ q, e i q) - L.layerSize i)) := by
  let encode := simsPowerLayerArraysEmbedding e hc M hbound hsupport heven
  calc
    _ ≤ Nat.card (SimsPowerLayerAlphabet L e i c) := Nat.card_le_card_of_injective encode encode.injective
    _ = _ := card_simsPowerLayerAlphabet e hpos
    _ ≤ _ := Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_left (powerSameLayerExponent_le (e i) hpos) _)

/-- A family of actual charts with the same ordered radices and a binary
basis projection has the fixed-profile bound on its distinct power arrays. -/
theorem card_range_simsPowerLayer_of_actualCharts {I V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (G : I → Type*) [∀ v, Group (G v)] [∀ v, Group.IsNilpotent (G v)]
    (X : ∀ v, SimsStoredWeightChart (G v) L (List.finRange n))
    (e : ∀ j, Fin (L.layerSize j) → ℕ) (hprofile : ∀ v, (X v).actual.radixExponent = e)
    (hpos : ∀ q, 0 < e i q) (hc : ∀ a, L.weight a ≤ c)
    (hbound : ∀ v p a, (X v).power p a < (X v).actual.rawRadix a)
    (π : ∀ v, SimsReadAddLayer (G v) i →+ V) (B : Module.Basis (Fin (L.layerSize i)) (ZMod 2) V)
    (hB : ∀ v q, π v ((X v).actual.homogeneousMark i (L.locate i q) (L.locate_weight i q).ge) = B q) :
    Nat.card (Set.range fun v p a => (X v).power (L.locate i p) a) ≤
      2 ^ (L.layerSize i * (∑ j ∈ Finset.Ioc i c, ∑ q, e j q) +
        (L.layerSize i - 1) * ((∑ q, e i q) - L.layerSize i)) := by
  apply card_simsPowerLayerArrays_le e hpos hc
  · rintro ⟨_, v, rfl⟩ p j q
    have hj : 1 ≤ j := (L.min_weight (L.locate j q)).trans_eq (L.locate_weight j q)
    have h := hbound v (L.locate i p) (L.locate j q)
    rw [(X v).actual.rawRadix_locate j hj q, hprofile v] at h
    exact h
  · rintro ⟨_, v, rfl⟩ p a ha
    exact (X v).power_support (L.locate i p) a ha
  · rintro ⟨_, v, rfl⟩ p q
    exact (X v).sameLayerPower_even (π v) B (hB v) p q (by rw [hprofile v]; exact hpos p)

end Erdos1160.Higman
