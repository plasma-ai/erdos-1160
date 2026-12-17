module

public import Erdos1160.MultipleMoments
public import Erdos1160.SimpleCharacterTest
public import Erdos1160.SmallDegree

import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.SimpleCharacterTest

/-!
# Involution moments at a specified Sylow count

If every character choice has centralizer of order `p`, the Sylow count
determines the normalizer order `p * t`. The involution equations then
apply with exactly `(p - 1) / t` exceptional characters.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

open CharacterRows SeedThirteen SeedFifteen

/-- When the first character test forces self-centralization, require
the two moment equations for the same normalizer. -/
def momentAtCount (n p r : ℕ) : Prop :=
  ∀ t ∈ socleFactoredDivisors (p - 1), characterChoice n p r t 1 0 →
    (∀ b ∈ socleFactoredDivisors (p - 1), characterChoice n p r b 1 0 →
      n / r = p * b ∧ b = t) →
    multipleMoments n p t ((p - 1) / t) = true

instance (n p r : ℕ) : Decidable (momentAtCount n p r) := by
  unfold momentAtCount
  infer_instance

theorem momentAtCount_of_simple {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {n p a : ℕ} [Fact p.Prime] (hn : 2 < n) (h₂ : 2 ∣ n)
    (he : n = p * a) (hna : ¬ p ∣ a) (hG : Nat.card G = n)
    (hns : ¬ Group.IsSolvable G) :
    momentAtCount n p (Nat.card (Sylow p G)) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  intro t ht hc hself
  have hp : p.Prime := Fact.out
  have ht' : 0 < t := lt_trans Nat.zero_lt_one hc.1
  rw [socleFactoredDivisors_eq] at ht
  have hp' : 2 < p := by
    have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (Nat.mem_divisors.mp ht).1
    have := hc.1
    omega
  have hall (Q : Sylow p G) : Nat.card Q = p ∧ Nat.card (centralizer (Q : Set G)) = p ∧
      Nat.card (normalizer (Q : Set G)) = p * t := by
    obtain ⟨hQ, _, _, b, hb, hchoice, hC⟩ :=
      actual_choice_at_count hn h₂ he hna hG hns Q (few_one G)
    obtain ⟨heq, rfl⟩ := hself b hb (realized_choice hchoice)
    have hN := (actual_incidence_conditions 10 hn hG he hna hns Q).2.1
    refine ⟨hQ, ?_, hN.trans heq⟩
    rw [hC, heq, Nat.div_self (Nat.mul_pos hp.pos ht'), mul_one]
  have rows := moment_rows_of_normalizer hG hns hp' h₂ hall (fun _ => true) (by intros; rfl)
  have hk := Nat.div_mul_cancel (Nat.mem_divisors.mp ht).1
  exact rows.multiple ht' hk (Nat.div_pos
    (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp ht).1) ht')
    (degree_sum hG) degree_one (degree_mem hG h₂ hns)

end Erdos1160

/-- info: 'Erdos1160.momentAtCount_of_simple' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.momentAtCount_of_simple
