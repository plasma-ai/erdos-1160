module

public import Erdos1160.HigmanSimsOuterProfileWitness
public import Erdos1160.HigmanSimsPowerArrayEncoding
public import Erdos1160.HigmanSimsPrescribedCutoff
public import Erdos1160.HigmanSimsSharpProfileExponent

import Erdos1160.HigmanSimsZeroLayerTransport
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Count group classes across the finite data of Sims charts
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {m d c : ℕ}

/-- The power words and the sharp fixed-profile class count use the same
radices, sites, and breadths. -/
noncomputable def SimsOuterProfile.totalExponent (P : SimsOuterProfile m d c) : ℕ :=
  simsPowerArrayExponent P.layout P.radixExponent c +
    P.sites.sharpRadixExponent P.radixExponent P.breadth c

private abbrev SimsRealizedPowerProfile (P : SimsOuterProfile m d c)
    (qualifies : (G : FiniteGrp.{0}) → P.Witness G → Prop) :=
  {a : SimsBoundedPowerArray P.layout P.radixExponent //
    ∃ G : FiniteGrp.{0}, Nat.card G = 2 ^ m ∧
      ∃ W : P.Witness G, qualifies G W ∧ W.chart.power = a.val}

/-- For each realized power array, choose a qualifying reference witness.
A uniform bound on the resulting class fibres gives the profile count. -/
theorem gWith_simsOuterProfilePowerUnion_le (P : SimsOuterProfile m d c)
    (qualifies : (G : FiniteGrp.{0}) → P.Witness G → Prop) (B : ℕ)
    (hfixed : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ m → ∀ W : P.Witness G, qualifies G W →
      gWith (fun H => ∃ V : P.Witness H, V.chart.power = W.chart.power ∧ qualifies H V) (2 ^ m) ≤ 2 ^ B) :
    gWith (fun G => ∃ W : P.Witness G, qualifies G W) (2 ^ m) ≤
      2 ^ (simsPowerArrayExponent P.layout P.radixExponent c + B) := by
  classical
  let I := SimsRealizedPowerProfile P qualifies
  let : Fintype I := Fintype.ofFinite _
  have hpow : Nat.card I ≤ 2 ^ simsPowerArrayExponent P.layout P.radixExponent c := by
    have hpos (i : ℕ) (j : Fin (P.layout.layerSize i)) : 0 < P.radixExponent i j :=
      P.1.one_le_blocksFun (P.layout.locate i j)
    exact (Nat.card_le_card_of_injective _ Subtype.val_injective).trans
      ((Nat.card_le_card_of_injective _
        (simsPowerArraysEmbedding P.radixExponent P.2.1.val.property).injective).trans_eq
        (card_simsPowerArrayAlphabet P.radixExponent hpos))
  let family (a : I) (G : FiniteGrp.{0}) :=
    ∃ W : P.Witness G, W.chart.power = a.val.val ∧ qualifies G W
  have hfibre (a : I) : gWith (family a) (2 ^ m) ≤ 2 ^ B := by
    obtain ⟨R, hR, V, hV, hpower⟩ := a.property
    simpa only [family, ← hpower] using hfixed R hR V hV
  calc
    _ ≤ ∑ a, gWith (family a) (2 ^ m) := by
      apply gWith_le_sum_of_order_cover
      rintro G hG ⟨W, hW⟩
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
      have heven (j : ℕ) (p t : Fin (P.layout.layerSize j)) :
          Even (W.chart.power (P.layout.locate j p) (P.layout.locate j t)) := by
        have hj : 0 < j := (P.layout.min_weight (P.layout.locate j p)).trans_eq (P.layout.locate_weight j p)
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
        exact W.even i p t
      let A := W.chart.toBoundedPowerArray P.radixExponent W.radix W.boundedPower heven
      exact ⟨⟨A, G, hG, W, hW, rfl⟩, W, rfl, hW⟩
    _ ≤ ∑ _a : I, 2 ^ B := Finset.sum_le_sum fun a _ => hfibre a
    _ = Nat.card I * 2 ^ B := by simp [Nat.card_eq_fintype_card]
    _ ≤ 2 ^ simsPowerArrayExponent P.layout P.radixExponent c * 2 ^ B := Nat.mul_le_mul_right _ hpow
    _ = _ := (pow_add _ _ _).symm

private theorem gWith_simsProfilePower_le (P : SimsOuterProfile m d c)
    (R : FiniteGrp.{0}) (hR : Nat.card R = 2 ^ m) (V : P.Witness R) (hc : 2 ≤ c) :
    gWith (fun G => ∃ W : P.Witness G, W.chart.power = V.chart.power) (2 ^ m) ≤
      2 ^ P.sites.sharpRadixExponent P.radixExponent P.breadth c := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsNilpotent R := (IsPGroup.of_card hR).isNilpotent
  let anchor : SimsCurrentWitness P.sites V.chart 0 :=
    { carrier := R
      chart := V.chart
      prior := SimsStoredChartPrefix.zero_of_blocks_power (fun _ _ _ => rfl) rfl
      boundedPower := V.boundedPower
      bounded := fun p q _ => V.boundedBracket p q
      second := V.second
      third := V.third }
  have hcover (G : FiniteGrp.{0}) (_ : Nat.card G = 2 ^ m)
      (hG : ∃ W : P.Witness G, W.chart.power = V.chart.power) :
      ∃ X : SimsStoredWeightChart G P.layout (List.finRange P.size),
        SimsStoredChartPrefix X V.chart (Finset.univ.sup P.layout.weight + 1) 0 ∧
        (∀ p t, X.power p t < X.actual.rawRadix t) ∧
        (∀ p q, p < q → ∀ t, X.bracket p q t < X.actual.rawRadix t) ∧
        (∀ j, X.bracket (P.sites.mark (P.sites.a j)) (P.sites.mark (P.sites.b j)) =
          fun t => if t = P.layout.locate 2 j then 1 else 0) ∧
        (∀ z, X.bracket (P.layout.locate 2 (P.sites.thirdSite z).1)
          (P.sites.mark (P.sites.thirdSite z).2) = fun t => if t = P.layout.locate 3 z then 1 else 0) ∧
        ∀ u, 0 < u → P.sites.breadth X.actual u = P.breadth u := by
    obtain ⟨W, hW⟩ := hG
    refine ⟨W.chart, ?_, W.boundedPower, fun p q _ => W.boundedBracket p q,
      W.second, W.third, W.breadth⟩
    exact SimsStoredChartPrefix.zero_of_blocks_power
      (fun j _ _ => congrArg List.ofFn (congrFun (W.radix.trans V.radix.symm) j)) hW
  simpa only [SimsCurrentSites.sharpProfileExponent, V.radix] using
    gWith_le_two_pow_simsSharpProfileExponent_of_cover P.breadth anchor V.breadth
      _ c hc P.2.1.val.property hcover

/-- Sum the sharply counted profiles over their realized power words. -/
theorem gWith_simsOuterProfile_le (P : SimsOuterProfile m d c) (hc : 2 ≤ c) :
    gWith (fun G => Nonempty (P.Witness G)) (2 ^ m) ≤ 2 ^ P.totalExponent := by
  have hfamily : (fun G : FiniteGrp.{0} => ∃ _ : P.Witness G, True) =
      (fun G : FiniteGrp.{0} => Nonempty (P.Witness G)) := by
    funext G
    exact propext ⟨fun ⟨W, _⟩ => ⟨W⟩, fun ⟨W⟩ => ⟨W, trivial⟩⟩
  rw [← hfamily]
  exact gWith_simsOuterProfilePowerUnion_le P (fun _ _ => True) _
    (fun G hG W _ => by simpa only [and_true] using gWith_simsProfilePower_le P G hG W hc)

/-- Sum the class counts over the realized outer profiles of the family. A
single numerical cap on the two costs of each realized profile suffices. -/
theorem gWith_le_simsOuterProfileUnion {B : ℕ} (family : FiniteGrp.{0} → Prop)
    (hm : 0 < m) (hc : 3 ≤ c)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ m → family G →
      ∃ P : SimsOuterProfile m d c, Nonempty (P.Witness G))
    (hbudget : ∀ P : SimsOuterProfile m d c,
      (∃ G : FiniteGrp.{0}, Nat.card G = 2 ^ m ∧ family G ∧ Nonempty (P.Witness G)) →
      P.totalExponent ≤ B) :
    gWith family (2 ^ m) ≤
      (2 ^ (m - 1) * (2 ^ (m + c) * ((d + 1) * (m ^ (d + 2 * (m - d)) * 2 ^ m)))) * 2 ^ B := by
  classical
  let I := {P : SimsOuterProfile m d c //
    ∃ G : FiniteGrp.{0}, Nat.card G = 2 ^ m ∧ family G ∧ Nonempty (P.Witness G)}
  let : Fintype I := Fintype.ofFinite _
  calc
    _ ≤ ∑ P : I, gWith (fun G => Nonempty (P.val.Witness G)) (2 ^ m) := by
      apply gWith_le_sum_of_order_cover
      intro G hG hF
      obtain ⟨P, hP⟩ := hcover G hG hF
      exact ⟨⟨P, G, hG, hF, hP⟩, hP⟩
    _ ≤ ∑ _ : I, 2 ^ B := by
      exact Finset.sum_le_sum fun P _ => (gWith_simsOuterProfile_le P.val (Nat.le_of_succ_le hc)).trans
        (Nat.pow_le_pow_right (by decide) (hbudget P.val P.property))
    _ = Nat.card I * 2 ^ B := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _
      ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans (card_simsOuterProfile_le hm hc))

/-- Every family of a specified rank at order `2^m` admits the verified
profile count, with a numerical budget over its realized profiles. -/
theorem gWith_le_simsRankProfileUnion {B : ℕ} (family : FiniteGrp.{0} → Prop)
    (hm : 0 < m) (hrank : ∀ G : FiniteGrp.{0}, Nat.card G = 2 ^ m → family G → Group.rank G = d)
    (hbudget : ∀ P : SimsOuterProfile m d (max 3 m),
      (∃ G : FiniteGrp.{0}, Nat.card G = 2 ^ m ∧ family G ∧ Nonempty (P.Witness G)) →
      P.totalExponent ≤ B) :
    gWith family (2 ^ m) ≤
      (2 ^ (m - 1) * (2 ^ (m + max 3 m) * ((d + 1) * (m ^ (d + 2 * (m - d)) * 2 ^ m)))) * 2 ^ B := by
  refine gWith_le_simsOuterProfileUnion family hm (le_max_left 3 m) ?_ hbudget
  intro G hG hF
  obtain ⟨S, ⟨C⟩⟩ := exists_simsPrescribedChart (IsPGroup.of_card hG)
  obtain ⟨P, W, _⟩ := C.exists_outerProfile hG (hrank G hG hF)
    (fun p => (C.weight_le_of_card hG p).trans (le_max_right 3 m))
  exact ⟨P, ⟨W⟩⟩

end Erdos1160.Higman
