module

public import Erdos1160.SolvableRadicalChiefFactorRecurrence
public import Erdos1160.SplitActionCount
import Erdos1160.Order1344Sylow
import all Erdos1160.Order1680RadicalFree
import all Erdos1160.Order2700NonsolvableCount
import Erdos1160.SingleSimpleSixtyRadicalFree
import Erdos1160.Order1260SimpleDivisors
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.SolvablePrimeIndexCyclic

/-!
# Radical quotients and prime-index normal subgroups at order 2520
-/

@[expose] public section

open Subgroup Finset

namespace Erdos1160

private def order2520ProperTerminals : Finset ℕ := {60, 120, 168, 360, 504}

private theorem order2520_proper_radical_free (Q : FiniteGrp.{0})
    (hd : Nat.card Q ∣ 2520) (hproper : Nat.card Q < 2520) (hpos : 1 < Nat.card Q)
    (hbot : solvableRadical Q = ⊥) : Nat.card Q ∈ order2520ProperTerminals := by
  have classify : ∀ d ∈ (2520 : ℕ).divisors, d < 2520 →
      d ∣ 1260 ∨ d ∣ 1680 ∨ d.primeFactors.card ≤ 2 ∨ d = 360 ∨ d = 504 := by decide +kernel
  rcases classify _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hproper with h | h | h | h | h
  · obtain ⟨h60, h720⟩ := sixty_dvd_and_card_dvd_720_of_simple_divisors Q h (by decide)
      (by decide) (fun H hi hn hH => @card_eq_sixty_of_simple_dvd_1260 H _ _ hi hn hH) hbot hpos
    have h180 : Nat.card Q ∣ 180 := Nat.dvd_gcd h h720
    have hc : ∀ d ∈ (180 : ℕ).divisors, 60 ∣ d → d = 60 ∨ d = 180 := by decide +kernel
    have he := (hc _ (Nat.mem_divisors.mpr ⟨h180, by decide⟩) h60).resolve_right
      (fun he => radical_ne_bot_of_card_180 Q he hbot)
    simp [order2520ProperTerminals, he]
  · have hh := order1680_radical_free_terminal_orders Q h hpos hbot
    have test : ∀ d ∈ ({60, 120, 168, 336} : Finset ℕ), d ∣ 2520 →
        d ∈ order2520ProperTerminals := by decide
    exact test _ hh hd
  · let : Group.IsSolvable Q := isSolvable_of_primeFactors_card_le_two Q h
    let : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp hpos
    exact (top_ne_bot ((order1680_no_solvable_normal_subgroup hbot) ⊤ inferInstance inferInstance)).elim
  · simp [order2520ProperTerminals, h]
  · simp [order2520ProperTerminals, h]

/-- A nonsimple radical-free group has a normal Hall subgroup of order 360 or 504. -/
private theorem order2520_radical_free_normal_hall (G : FiniteGrp.{0}) (hG : Nat.card G = 2520)
    (hbot : solvableRadical G = ⊥) (hns : ¬ IsSimpleGroup G) :
    ∃ T : Subgroup G, T.Normal ∧
      ((Nat.card T = 360 ∧ T.index = 7) ∨ (Nat.card T = 504 ∧ T.index = 5)) := by
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; decide)
  obtain ⟨N, hn, hb, ht⟩ : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
    by_contra h
    apply hns
    constructor
    intro N hn
    by_cases hb : N = ⊥
    · exact Or.inl hb
    · exact Or.inr (by by_contra ht; exact h ⟨N, hn, hb, ht⟩)
  let : N.Normal := hn
  have proper (K : Subgroup G) [K.Normal] (hb : K ≠ ⊥) (ht : K ≠ ⊤) :
      Nat.card K ∈ order2520ProperTerminals := by
    apply order2520_proper_radical_free (FiniteGrp.of K) (hG ▸ K.card_subgroup_dvd_card)
      ((card_lt_of_lt (lt_top_iff_ne_top.mpr ht)).trans_eq (card_top.trans hG))
      (K.one_lt_card_iff_ne_bot.mpr hb)
    exact order1680_normal_solvableRadical_eq_bot (order1680_no_solvable_normal_subgroup hbot) K
  let Q := G ⧸ N
  let : Nontrivial Q := Finite.one_lt_card_iff_nontrivial.mp
    (N.index_eq_card ▸ one_lt_index_of_ne_top ht)
  have hsize : Nat.card Q = 2520 / Nat.card N := by
    rw [← hG, ← N.index_eq_card, N.index_eq_card_div]
  have hsmall : ∀ d ∈ order2520ProperTerminals, 2520 / d ∣ 1260 ∧ ¬ 60 ∣ 2520 / d := by decide +kernel
  obtain ⟨hdQ, h60Q⟩ := hsmall _ (proper N hb ht)
  let : Group.IsSolvable Q := by
    by_contra h
    exact h60Q (hsize ▸ sixty_dvd_card_of_nonsolvable_dvd_1260 (hsize.symm ▸ hdQ) h)
  let : WellFoundedGT (Subgroup Q) := Finite.wellFounded_of_trans_of_irrefl _
  obtain ⟨K, hK, hc⟩ := (eq_top_or_exists_le_coatom (commutator Q)).resolve_left
    (Group.IsSolvable.commutator_lt_top_of_nontrivial Q).ne
  let : K.Normal := Subgroup.Normal.of_commutator_le Q hc
  let : IsMulCommutative (Q ⧸ K) := Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hc
  let : IsSimpleGroup (Q ⧸ K) := Group.isSimpleGroup_of_isCoatom hK
  have hp : K.index.Prime := K.index_eq_card.symm ▸
    Group.is_simple_iff_prime_card.mp (inferInstance : IsSimpleGroup (Q ⧸ K))
  let T := K.comap (QuotientGroup.mk' N)
  have hi : T.index = K.index := K.index_comap_of_surjective (QuotientGroup.mk'_surjective N)
  have hpT : T.index.Prime := hi.symm ▸ hp
  have hTbot : T ≠ ⊥ := by
    intro h
    rw [h, index_bot, hG] at hpT
    exact (by decide : ¬ (2 = 1 ∨ 2 = 2520)) ((Nat.dvd_prime hpT).mp (by decide))
  have hTtop : T ≠ ⊤ := by
    intro h
    rw [h, index_top] at hpT
    exact Nat.not_prime_one hpT
  have hidx : T.index = 2520 / Nat.card T := by rw [T.index_eq_card_div, hG]
  have cases : ∀ d ∈ order2520ProperTerminals, (2520 / d).Prime →
      ((d = 360 ∧ 2520 / d = 7) ∨ (d = 504 ∧ 2520 / d = 5)) := by decide +kernel
  exact ⟨T, inferInstance, hidx.symm ▸ cases _ (proper T hTbot hTtop) (hidx ▸ hpT)⟩

end Erdos1160
