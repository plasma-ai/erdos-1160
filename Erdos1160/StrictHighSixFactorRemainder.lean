module

public import Erdos1160.StrictHighDiagonalRemainder
public import Erdos1160.FivePrimeFactorProductSocle
import Erdos1160.Order3600Simple
import all Erdos1160.StrictHighFrobeniusFactors
import all Erdos1160.StrictBinaryHeavyCatalogueRemainder
import all Erdos1160.StrictHighSocleExcessRemainder
import all Erdos1160.StrictBinaryHeavyProductSocleRemainder
import all Erdos1160.StrictLargeOddPartAfterSmallPermutation
import all Erdos1160.StrictLargeOddPartAfterSmallPermutationAndTwentyOneAndBinaryHeavy
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Ring

/-! # The strict high remainder requires a noncatalogue simple socle factor of length at least six -/

@[expose] public section

open Finset

namespace Erdos1160

/-- Five-factor bounds and the prior catalogues apply simultaneously in the same product. -/
def highBinaryHeavySixFactorClass (a : ℕ → ℕ) (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  highBinaryHeavyAfterDiagonalClass a m n G ∨ HasSolvableRadicalQuotientIn HasFiveFactorOrClassicalProductSocle G

private abbrev HighRowCount (L m : ℕ) (P : ℕ → FiniteGrp.{0} → Prop) : Prop :=
  L * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
    gWith (P n) n) ≤ g (2 ^ m)

private theorem highRowCount_or {L m : ℕ} {P Q : ℕ → FiniteGrp.{0} → Prop}
    (hp : HighRowCount (2 * L) m P) (hq : HighRowCount (2 * L) m Q) : HighRowCount L m (fun n G => P n G ∨ Q n G) := by
  classical
  let s := (Ico 1 (2 ^ m)).filter fun n => 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2
  have hh (n : ℕ) : gWith (fun G => P n G ∨ Q n G) n ≤ gWith (P n) n + gWith (Q n) n := by
    let X : Fin 2 → FiniteGrp.{0} → Prop := ![P n, Q n]
    have h := Higman.gWith_le_sum_of_order_cover X (n := n) (P := fun G => P n G ∨ Q n G) (by
      rintro _ _ (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩)
    simpa [X, Fin.sum_univ_two] using h
  have he := sum_le_sum (s := s) fun n _ => hh n
  rw [sum_add_distrib] at he
  refine (Nat.mul_le_mul_left L he).trans ?_
  apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
  calc
    _ = (2 * L) * (∑ n ∈ s, gWith (P n) n) + (2 * L) * (∑ n ∈ s, gWith (Q n) n) := by ring
    _ ≤ g (2 ^ m) + g (2 ^ m) := Nat.add_le_add hp hq
    _ = _ := (two_mul _).symm

theorem mul_sum_high_binary_heavy_six_factor_le (a : ℕ → ℕ) {m : ℕ} (hm : 256 ≤ m) (hpower : PowerUpperBound 56 16) :
    1024 * (∑ n ∈ Ico 1 (2 ^ m) with 165 ≤ (oddPart n).log2 ∧ 5 * m < 7 * n.factorization 2,
      gWith (highBinaryHeavySixFactorClass a m n) n) ≤ g (2 ^ m) := by
  let C (n : ℕ) := HasBoundedCoreWithRadicalQuotientIn (HasLowCostSocleProfileWith
    rankSylowNormalizerSimpleCensus (highSocleExcessBits (n.factorization 2) m)) (highSocleCoreCutoff (n.factorization 2) m)
  let R (n : ℕ) := HasBoundedCoreWithRadicalQuotientIn (HasAffordableTerminalOrder
    (highSocleExcessBits (n.factorization 2) m)) (highSocleCoreCutoff (n.factorization 2) m)
  let P := HasAffordableTerminalPermutation m
  let J (_ : ℕ) := HasSolvableRadicalQuotientIn IsHigherProjectiveDiagonalType
  let O := HasSmallCoreWithRadicalQuotientIn HasHigherProjectiveSocleWithRankTwoQuotient
  let V (_ : ℕ) := HasSolvableRadicalQuotientIn HasFiveFactorOrClassicalProductSocle
  have hb : 32768 * 16 ≤ 2 ^ m := (show 2 ^ 19 ≤ 2 ^ m from Nat.pow_le_pow_right (by decide) (by omega))
  have hb' : 16384 * 16 ≤ 2 ^ m := (show 2 ^ 18 ≤ 2 ^ m from Nat.pow_le_pow_right (by decide) (by omega))
  have hC : HighRowCount 16384 m C := mul_sum_wide_core_socle_normalizer_profiles_le hpower (high_row_power_cutoff m) hb'
  have hV : HighRowCount 16384 m V := mul_sum_high_fiveFactorOrClassical_radical_quotients_le hpower (high_row_power_cutoff m) hb'
  have hR : HighRowCount 32768 m R := mul_sum_wide_core_socle_regular_orders_le hpower (high_row_power_cutoff m) hb
  have hP : HighRowCount 32768 m P := mul_sum_high_terminal_permutation_le hpower (high_row_power_cutoff m) hb
  have hJ : HighRowCount 32768 m J := mul_sum_high_higherProjectiveDiagonal_radical_quotients_le hpower (high_row_power_cutoff m) hb
  have hO : HighRowCount 32768 m O := mul_sum_high_higherProjectiveSocleWithRankTwoQuotient_le hpower (high_row_power_cutoff m) hb
  have hleft := highRowCount_or (L := 8192) hC hV
  have hright := highRowCount_or (L := 8192) (highRowCount_or (L := 16384) hR hP) (highRowCount_or (L := 16384) hJ hO)
  refine le_trans (Nat.mul_le_mul_left 1024 (sum_le_sum ?_)) (mul_sum_high_socle_union_le a hm hpower _ _ hleft hright)
  intro n _
  apply Higman.gWith_le_of_order_cover
  rintro G _ ((((h | h | h | h) | h) | h | h) | h)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr h)))

/-- The surviving simple group is an actual direct factor and has at least six prime factors. -/
def HasNoncatalogueSixFactor (D : FiniteGrp.{0}) : Prop :=
  ∃ (k : ℕ) (F : Fin (k + 1) → FiniteGrp.{0}), Nonempty (socle D ≃* (∀ i, F i)) ∧
    (∀ i, IsSimpleGroup (F i) ∧ ¬ IsMulCommutative (F i)) ∧
    ∃ i, ¬ IsAlternatingOrProjectiveTwoFactor (F i) ∧
      let d := Nat.card (F i)
      d ∣ Nat.card D ∧ 336 ≤ d ∧ 6 ≤ d.primeFactorsList.length ∧ 3 ≤ d.primeFactors.card ∧
        (8 ∣ d ∨ 12 ∣ d) ∧ FrobeniusSimpleOrderCondition d

theorem hasNoncatalogueSixFactor_of_strict_complement {a : ℕ → ℕ} {m n : ℕ} {G : FiniteGrp.{0}}
    (h : strictHighTerminalFactorClass a m n G) (hc : ¬ HasSolvableRadicalQuotientIn HasFiveFactorOrClassicalProductSocle G) :
    HasNoncatalogueSixFactor (FiniteGrp.of (G ⧸ solvableRadical G)) := by
  classical
  let D := FiniteGrp.of (G ⧸ solvableRadical G)
  have hrad := quotient_solvableRadical_no_solvable_normal_subgroup G
  obtain ⟨k, F, ⟨e⟩, hF, _⟩ := hasNoncatalogueFrobeniusSocleFactor_of_strictHighTerminalFactorClass h
  have hcard : (∏ i, Nat.card (F i)) ∣ Nat.card D := by
    have he := Nat.card_congr e.toEquiv
    rw [Nat.card_pi] at he
    exact he ▸ (socle D).card_subgroup_dvd_card
  have hi : ∃ i, ¬ IsFiveFactorOrClassicalSocleFactor (F i) := by
    by_contra! hh
    exact hc ⟨D, ⟨MulEquiv.refl _⟩, k, fun i => Nat.card (F i), F, fun i => ⟨rfl, hh i⟩, hrad, ⟨e⟩⟩
  obtain ⟨i, hi⟩ := hi
  let : IsSimpleGroup (F i) := (hF i).1
  have hcat := fun he => hi (Or.inl he)
  have hgt : 6 ≤ (Nat.card (F i)).primeFactorsList.length := by
    by_contra! hh
    exact hi (Or.inr ⟨(hF i).1, (hF i).2, by omega⟩)
  obtain ⟨_, _, hpr, hd, hw⟩ := noncatalogue_simple_order_restrictions (F i) (hF i).2 hcat
  have hsize : 336 ≤ Nat.card (F i) := by
    by_contra! hh
    have htest : ∀ d : Fin 336, 6 ≤ d.val.primeFactorsList.length → 3 ≤ d.val.primeFactors.card →
        (8 ∣ d.val ∨ 12 ∣ d.val) → d.val = 240 := by decide +kernel
    have he := htest ⟨_, hh⟩ hgt hpr hd
    change Nat.card (F i) = 240 at he
    have hns : ¬ Group.IsSolvable (F i) := fun hs => (hF i).2 ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
    have hx := card_cases_of_simple_dvd_3600 (F i) hns (by rw [he]; decide)
    omega
  exact ⟨k, F, ⟨e⟩, hF, i, hcat, (dvd_prod_of_mem (fun j => Nat.card (F j)) (mem_univ i)).trans hcard,
    hsize, hgt, hpr, hd, hw⟩

/-- Only an uncounted terminal with a noncatalogue simple direct factor of length at least six remains. -/
def StrictHighAfterSixFactorAt (a : ℕ → ℕ) (m : ℕ) : Prop :=
  1024 * (∑ n ∈ strictHighBinaryHeavyProductSocleOrders m,
    gWith (fun G => strictBeforeFieldProjectiveClass m n G ∧ strictHighAfterTerminalPermutationClass a m n G ∧
      ¬ highProjectiveDiagonalOrOuterClass n G ∧ ¬ HasSolvableRadicalQuotientIn HasFiveFactorOrClassicalProductSocle G ∧
        HasNoncatalogueSixFactor (FiniteGrp.of (G ⧸ solvableRadical G))) n) ≤ 23 * g (2 ^ m)

theorem strictHighBinaryHeavyAfterFamilyAt_of_sixFactor {a : ℕ → ℕ} {m : ℕ}
    (h : StrictHighAfterSixFactorAt a m) : StrictHighBinaryHeavyAfterFamilyAt (highBinaryHeavySixFactorClass a m) m := by
  classical
  refine le_trans (Nat.mul_le_mul_left 1024 (sum_le_sum ?_)) h
  intro n hn
  simp only [strictHighBinaryHeavyProductSocleOrders, strictSmallPermutationOrders, mem_filter, mem_Ico] at hn
  apply Higman.gWith_le_of_order_cover
  rintro G hG ⟨hb, hc⟩
  have hp := (strictHighAfterTerminalPermutationClass_iff hG hn.1.1.2 hn.2.1).mpr (fun hp => hc (Or.inl (Or.inl hp)))
  have hv := fun hv => hc (Or.inr hv)
  exact ⟨hb, hp, fun hj => hc (Or.inl (Or.inr hj)), hv, hasNoncatalogueSixFactor_of_strict_complement hp.1 hv⟩

theorem strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_sixFactor {a : ℕ → ℕ} {m : ℕ}
    (hm : 256 ≤ m) (hpower : PowerUpperBound 56 16) (h : StrictHighAfterSixFactorAt a m)
    (hother : StrictLargeOddPartAfterProjectiveOrProductSocleAt m) : StrictLargeOddPartAfterSmallPermutationAndTwentyOneAt m :=
  strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_high_family_remainders _ hm hpower
    (mul_sum_high_binary_heavy_six_factor_le a hm hpower) (strictHighBinaryHeavyAfterFamilyAt_of_sixFactor h) hother

end Erdos1160

/-- info: 'Erdos1160.strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_sixFactor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.strictLargeOddPartAfterSmallPermutationAndTwentyOneAt_of_sixFactor
