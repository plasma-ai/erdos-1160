module

public import Erdos1160.HigmanSimsVariableWedgeLeastCoreUnion
import all Erdos1160.HigmanSimsRawBreadthPairs
import Mathlib.Analysis.Real.Sqrt

/-!
# Cubic rank deficit for binary Sims profiles
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

/-- The off-critical cubic deficit pays for the positive higher digits and the
profile metadata. The exact strict-pair breadth is still available on the right. -/
structure SimsOffCriticalBinaryShape (P : SimsOuterProfile m d c) : Prop where
  binaryFirst : ∀ j, P.radixExponent 1 j = 1
  binarySecond : ∀ j, P.radixExponent 2 j = 1
  budget :
    let z := m - d
    let r := P.layout.layerSize 2
    let cost := (P.coreSize + 1) * (r * (z - r) + P.higherPairs)
    let credit := (d - P.coreSize).choose 2 * P.totalBreadth
    54 * (cost : ℝ) + 162 * (m : ℝ) ^ 2 ≤
      ((d : ℝ) - 2 * z) ^ 2 * (4 * d + z) + 54 * credit

def HasSimsOffCriticalBinaryProfile (m : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ (d : Fin (m + 1)) (c : {j : Fin (m + 1) // 3 ≤ j.val})
    (P : SimsOuterProfile m d.val c.val.val), Nonempty (P.Witness G) ∧ SimsOffCriticalBinaryShape P

/-- No breadth information is needed when the distance of the first rank from
twice the order complement pays for the worst possible higher-layer cost. -/
theorem simsOffCriticalBinaryShape_of_rank_gap (hc : 3 ≤ c)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1)
    (hd : d ≤ m) (hrank : 5 * (m - d) ≤ 3 * d)
    (hgap : 4 * ((P.coreSize : ℝ) + 1) * (m - d : ℕ) + 64 * m ≤
      ((d : ℝ) - 2 * (m - d : ℕ)) ^ 2) : SimsOffCriticalBinaryShape P := by
  refine ⟨h₁, h₂, ?_⟩
  let z := m - d
  let r := P.layout.layerSize 2
  let H := z - r
  let s := P.coreSize
  let T := P.higherPairs
  have hrz : r ≤ z := SimsOuterProfile.Witness.secondRank_le_orderComplement hc h₁ h₂
  have hzr : r + H = z := Nat.add_sub_of_le hrz
  have hm : d + z = m := Nat.add_sub_of_le hd
  have hT : 2 * T ≤ H ^ 2 := twice_higherPairs_le h₁ h₂
  have hp : 2 * (r * H + T) ≤ z ^ 2 := by
    rw [← hzr]
    nlinarith only [hT, Nat.zero_le (r ^ 2)]
  have hpR : 2 * ((r : ℝ) * H + T) ≤ (z : ℝ) ^ 2 := by exact_mod_cast hp
  have hmR : (d : ℝ) + z = m := by exact_mod_cast hm
  have hrankR : 5 * (z : ℝ) ≤ 3 * d := by exact_mod_cast hrank
  have hcharge := mul_le_mul_of_nonneg_left hpR (show 0 ≤ (s : ℝ) + 1 by positivity)
  have hcoef : 27 * (z : ℝ) ≤ 4 * (4 * (d : ℝ) + z) := by linarith only [hrankR, Nat.cast_nonneg (α := ℝ) z]
  have hmeta : 162 * (m : ℝ) ≤ 64 * (4 * (d : ℝ) + z) := by linarith only [hrankR, hmR, Nat.cast_nonneg (α := ℝ) z]
  have hc' := mul_le_mul_of_nonneg_left hcoef (show 0 ≤ ((s : ℝ) + 1) * z by positivity)
  have hm' := mul_le_mul_of_nonneg_right hmeta (show (0 : ℝ) ≤ m by positivity)
  have hg := mul_le_mul_of_nonneg_right hgap (show 0 ≤ 4 * (d : ℝ) + z by positivity)
  change 54 * (↑((s + 1) * (r * H + T)) : ℝ) + 162 * (m : ℝ) ^ 2 ≤
    ((d : ℝ) - 2 * z) ^ 2 * (4 * d + z) + 54 * (↑((d - s).choose 2 * P.totalBreadth) : ℝ)
  change (4 * ((s : ℝ) + 1) * z + 64 * m) * (4 * (d : ℝ) + z) ≤ _ at hg
  push_cast only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  nlinarith only [hcharge, hc', hm', hg,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) ((d-s).choose 2)) (Nat.cast_nonneg (α := ℝ) P.totalBreadth)]

/-- The exact deficit from the leading cubic is (d−2z)²(4d+z)/54. -/
theorem SimsOffCriticalBinaryShape.exponent_le (S : SimsOffCriticalBinaryShape P)
    {G : Type} [Group G] [Finite G] [Group.IsNilpotent G] (W : P.Witness G)
    (hc : 3 ≤ c) (hd : d ≤ m) :
    (P.totalExponent : ℝ) ≤ (2 / 27 : ℝ) * m ^ 3 - (5 / 2) * m ^ 2 := by
  let z := m - d
  let r := P.layout.layerSize 2
  let cost := (P.coreSize + 1) * (r * (z - r) + P.higherPairs)
  let credit := (d - P.coreSize).choose 2 * P.totalBreadth
  have h := W.totalExponent_add_breadth_le_pairs hc S.binaryFirst S.binarySecond
  have hNat : P.totalExponent + credit ≤ z * d.choose 2 + d * z + cost :=
    h.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.mul_le_mul_left z (Nat.sub_le (d.choose 2) r)) _) _)
  have hR := (Nat.cast_le (α := ℝ)).mpr hNat
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_choose_two] at hR
  have hm : (d : ℝ) + z = m := by exact_mod_cast Nat.add_sub_of_le hd
  have hb : 54 * (cost : ℝ) + 162 * (m : ℝ) ^ 2 ≤
    ((d : ℝ) - 2 * z)^2 * (4 * d + z) + 54 * credit := S.budget
  have he : ((d : ℝ) - 2 * z) ^ 2 * (4 * d + z) =
      4 * (m : ℝ) ^ 3 - 27 * (d : ℝ) ^ 2 * z := by
    rw [← hm]
    ring
  have hdz : (d : ℝ) * z ≤ (m : ℝ) ^ 2 := by
    rw [← hm]
    nlinarith only [sq_nonneg (d : ℝ), sq_nonneg (z : ℝ),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg (α := ℝ) z)]
  nlinarith only [hR, hb, he, hdz]

/-- The triangular complement bounds every large surviving intrinsic core by
the square root of three times the order complement. -/
theorem simsCore_sq_le_three_mul_of_triangular_complement {s r z : ℕ}
    (hz : 3072 ≤ z) (hr : r ≤ z) (hs : s ≤ 95 ∨ ¬ r + 4 ≤ (s - 1).choose 2) :
    s ^ 2 ≤ 3 * z := by
  rcases le_or_gt s 95 with h | h
  · have hsq := Nat.pow_le_pow_left h 2
    omega
  have ht : ¬ r + 4 ≤ (s - 1).choose 2 := hs.resolve_left (by omega)
  let t := s - 1
  have he : s = t + 1 := by dsimp [t]; omega
  have htgap : t.choose 2 ≤ r + 3 := by
    change ¬ r + 4 ≤ t.choose 2 at ht
    omega
  have htR : ((t.choose 2 : ℕ) : ℝ) ≤ (r : ℝ) + 3 := by exact_mod_cast htgap
  rw [Nat.cast_choose_two] at htR
  have hsR : (s : ℝ) = t + 1 := by exact_mod_cast he
  have ht₉₅ : (95 : ℝ) ≤ t := by exact_mod_cast (by omega : 95 ≤ t)
  have hmono := mul_nonneg (sub_nonneg.mpr ht₉₅) (Nat.cast_nonneg (α := ℝ) t)
  have hR : (r : ℝ) ≤ z := by exact_mod_cast hr
  have hgoal : (s : ℝ) ^ 2 ≤ 3 * z := by
    rw [hsR]
    nlinarith only [htR, ht₉₅, hmono, hR]
  exact_mod_cast hgoal

/-- The two counted families exhaust the realized binary profiles outside
a sublinear band about d=2z, independently of the later heights. -/
theorem simsVariableWedge_or_offCriticalBinary_of_rank {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    (W : P.Witness G) (S : SimsPrescribedFirstSecond G) (hs : P.coreSize = S.flag.length)
    (hd : d ≤ m) (hc : 3 ≤ c) (hcm : c ≤ m)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1)
    (hz : 3072 ≤ m - d) (hrank : 5 * (m - d) ≤ 3 * d)
    (hgap : 4 * (Real.sqrt (3 * ↑(m - d : ℕ)) + 1) * ↑(m - d : ℕ) + 64 * m ≤
      ((d : ℝ) - 2 * ↑(m - d : ℕ)) ^ 2) :
    HasSimsVariableWedgeLeastCoreProfile m G ∨ HasSimsOffCriticalBinaryProfile m G := by
  by_cases hw : 96 ≤ P.coreSize ∧ P.layout.layerSize 2 + 4 ≤ (P.coreSize - 1).choose 2
  · exact Or.inl ⟨⟨d, by omega⟩, ⟨⟨c, by omega⟩, hc⟩, P, W, S,
      ⟨hrank, h₁, h₂, hw.1, hw.2⟩, hs⟩
  have hr := SimsOuterProfile.Witness.secondRank_le_orderComplement (P := P) hc h₁ h₂
  have hsq := simsCore_sq_le_three_mul_of_triangular_complement hz hr (by omega : P.coreSize ≤ 95 ∨
    ¬ P.layout.layerSize 2 + 4 ≤ (P.coreSize - 1).choose 2)
  have hsR : (P.coreSize : ℝ) ≤ Real.sqrt (3 * ↑(m - d : ℕ)) := by
    have hcast : (P.coreSize : ℝ)^2 ≤ 3 * ↑(m - d : ℕ) := by exact_mod_cast hsq
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr hcast
  have hscaled := mul_le_mul_of_nonneg_right hsR (show 0 ≤ (↑(m - d : ℕ) : ℝ) by positivity)
  exact Or.inr ⟨⟨d, by omega⟩, ⟨⟨c, by omega⟩, hc⟩, P, ⟨W⟩,
    simsOffCriticalBinaryShape_of_rank_gap hc h₁ h₂ hd hrank (by linarith only [hscaled, hgap])⟩

end Erdos1160.Higman
