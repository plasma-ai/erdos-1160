module

public import Erdos1160.CumulativeFourteenStructuralResidual
public import Erdos1160.FourPrimeFactorSimpleOrders
public import Erdos1160.IntervalCharacterMoments
public import Erdos1160.LinkedSylowNormalizerIncidence
public import Erdos1160.SimpleCharacterTest
public import Erdos1160.SimpleChiefPointwise

import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OrderSevenHundredSixtySylow
import Erdos1160.OrderThreeHundredEightySylow
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.SimpleOrderSixty

/-!
# Testing possible simple divisors of an order

For each prime dividing the order exactly once, use one Sylow count in
the normalizer and character tests. If only order sixty survives, the alternating
group on five points supplies the two generators and the census.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- The Sylow subgroups at this prime have prime order. -/
def PrimeDividesOnce (s p : ℕ) : Prop := p.Prime ∧ p ∣ s ∧ ¬ p ∣ s / p

/-- Necessary conditions on the order of a nonabelian simple group other than
the alternating group on five points. The function `f` gives simultaneous Sylow counts. -/
structure PossibleSimpleOrder (s : ℕ) : Prop where
  factors : 5 ≤ s.primeFactorsList.length
  binary : 8 ∣ s ∨ 12 ∣ s
  sylow : SeedThirteen.sylowNecessary s
  square : ¬ SeedFourteen.squareObstruction s
  nineteen : s ≠ 760
  counts : ∃ f : ℕ → ℕ, ∀ p, PrimeDividesOnce s p →
    f p ∈ (s / p).divisors ∧ primeSylowIncidenceConditions 10 s p (f p) ∧
      SeedFifteen.characterAtCount s p (f p) ∧ momentAtCount s p (f p) ∧
      ∀ q, PrimeDividesOnce s q → p ≠ q → linkedSylowIncidence s p q (f p) (f q)

theorem possible_of_simple_ne_sixty (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hns : ¬ Group.IsSolvable G) (hne : Nat.card G ≠ 60) :
    PossibleSimpleOrder (Nat.card G) := by
  have hb := eight_or_twelve_dvd_card_of_nonsolvable G hns
  refine ⟨?_, hb, SeedThirteen.sylowNecessary_of_simple G hns, ?_, ?_, ?_⟩
  · by_contra! hl
    exact hne (card_eq_sixty_of_nonsolvable_of_factor_length_le_four G hns (by omega))
  · rintro ⟨p, hp, he, hcop⟩
    obtain ⟨d, hd, hgt, hmod, hn⟩ :=
      SeedThirteen.exists_square_sylow_nontrivial_action G hns hp he
    exact hn (hcop d hd hgt hmod)
  · intro h
    obtain ⟨K, hnK, hK⟩ := order760_has_normal_nineteen order380_has_normal_nineteen h
    let : K.Normal := hnK
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with he | he
    · rw [he, card_bot] at hK
      contradiction
    · rw [he, card_top, h] at hK
      contradiction
  · have hgt : 2 < Nat.card G := by
      rcases hb with h | h
      · exact lt_of_lt_of_le (by decide : 2 < 8) (Nat.le_of_dvd Nat.card_pos h)
      · exact lt_of_lt_of_le (by decide : 2 < 12) (Nat.le_of_dvd Nat.card_pos h)
    refine ⟨fun p => Nat.card (Sylow p G), ?_⟩
    rintro p ⟨hp, hd, hq⟩
    let : Fact p.Prime := ⟨hp⟩
    have ha (P : Sylow p G) := actual_incidence_conditions 10 hgt rfl
      (Nat.mul_div_cancel' hd).symm hq hns P
    obtain ⟨_, _, hr, hi⟩ := ha default
    have h₂ : 2 ∣ Nat.card G := by rcases hb with h | h <;> omega
    refine ⟨hr, hi, ?_, ?_, ?_⟩
    · exact SeedFifteen.characterAtCount_of_simple hgt h₂ (Nat.mul_div_cancel' hd).symm hq rfl hns
    · exact momentAtCount_of_simple hgt h₂ (Nat.mul_div_cancel' hd).symm hq rfl hns
    rintro q ⟨hq', hd', hh⟩ _
    let : Fact q.Prime := ⟨hq'⟩
    let Q : Sylow q G := default
    obtain ⟨hQ, hM, _⟩ := actual_incidence_conditions 10 hgt rfl
      (Nat.mul_div_cancel' hd').symm hh hns Q
    exact linkedSylowIncidence_of_actual (fun P => (ha P).1) (fun P => (ha P).2.1) Q hQ hM

/-- If every nonabelian simple divisor has order sixty, the two hypotheses on
simple groups in the cubic estimate follow from the alternating group of degree five. -/
theorem pointwise_of_no_other_simple_order {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m)
    (hm : 16 ≤ m) (ha : 4 * n.factorization 2 + 12 ≤ 3 * m)
    (hs : m < 27 → 4 * n.factorization 2 + 16 ≤ 3 * m)
    (h : ∀ s, s ∣ n → ¬ PossibleSimpleOrder s) : g n ≤ g (2 ^ m) := by
  have halt (G : FiniteGrp.{0}) (hd : Nat.card G ∣ n) (hg : IsSimpleGroup G)
      (hnc : ¬ IsMulCommutative G) : IsAlternatingSimpleType G := by
    let : IsSimpleGroup G := hg
    have hns : ¬ Group.IsSolvable G :=
      fun ht => hnc (isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr ht))
    have he : Nat.card G = 60 := by
      by_contra he
      exact h _ hd (possible_of_simple_ne_sixty G hns he)
    exact ⟨5, le_rfl, mulEquiv_alternating_five_of_simple_sixty he⟩
  apply pointwise_of_simple_census hn hnm hm ha hs
  · intro G hd hg hnc
    obtain ⟨d, hd', ⟨e⟩⟩ := halt G hd hg hnc
    exact (Group.rank_congr e).le.trans (rank_alternating_fin_le_two hd')
  · intro s hd
    refine le_trans ?_ ((gWith_alternating_simple_type_le_one s).trans (by decide : 1 ≤ 15))
    exact Higman.gWith_le_of_order_cover (fun G he hG => halt G (he ▸ hd) hG.1 hG.2)

end Erdos1160

/-- info: 'Erdos1160.pointwise_of_no_other_simple_order' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.pointwise_of_no_other_simple_order
