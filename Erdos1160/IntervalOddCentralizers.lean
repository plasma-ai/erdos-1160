module

public import Erdos1160.MultipleExclusions

import all Erdos1160.MultipleExclusions
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.SimpleCharacterTest

/-!
# Restricting the involution column with a second prime

If every Sylow subgroup for a second prime has prime order and odd
centralizer, the prime divides every involution class size. Impose
this restriction before searching the traces.
-/

@[expose] public section

open Subgroup

namespace Erdos1160.CharacterRows

open SeedThirteen SeedFifteen

/-- Test oddness of every centralizer allowed by the character equations. -/
def oddCentralizers (n q a : ℕ) : Prop :=
  ∀ r ∈ socleFactoredDivisors a, primeSylowIncidenceConditions 10 n q r →
    ∀ t ∈ socleFactoredDivisors (q - 1), characterChoice n q r t 1 0 →
      ¬ 2 ∣ q * (n / r / (q * t))

instance (n q a : ℕ) : Decidable (oddCentralizers n q a) := by
  unfold oddCentralizers
  infer_instance

theorem oddCentralizers.dvd_class {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    {n q a : ℕ} [Fact q.Prime] (h : oddCentralizers n q a)
    (hn : 2 < n) (h₂ : 2 ∣ n) (he : n = q * a) (hna : ¬ q ∣ a)
    (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G) (z : G) (hz : orderOf z = 2) :
    q ∣ Nat.card (ConjClasses.mk z).carrier := by
  classical
  have hq : q.Prime := Fact.out
  have hd : q ∣ Nat.card (ConjClasses.mk z).carrier *
      Nat.card (centralizer ({z} : Set G)) := by
    rw [ConjClasses.nat_card_carrier_mul_card_centralizer, hG, he]
    exact dvd_mul_right _ _
  apply (hq.dvd_mul.mp hd).resolve_right
  intro hc
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := centralizer ({z} : Set G)) q hc
  let R := zpowers (y : G)
  have hR : Nat.card R = q := (Nat.card_zpowers _).trans ((orderOf_coe y).trans hy)
  let T : Sylow q G := default
  have hT := (actual_incidence_conditions 10 hn hG he hna hns T).1
  let P := Sylow.ofCard R (hR.trans (hT.symm.trans T.card_eq_multiplicity))
  have hmem : z ∈ centralizer (P : Set G) := by
    change z ∈ centralizer (zpowers (y : G) : Set G)
    rw [zpowers_eq_closure, centralizer_closure]
    exact mem_centralizer_singleton_iff.mpr (mem_centralizer_singleton_iff.mp y.property).symm
  have hdiv := (centralizer (P : Set G)).orderOf_dvd_natCard hmem
  obtain ⟨_, hr, _, t, ht, ht', heq⟩ := actual_choice_at_count hn h₂ he hna hG hns P (few_one G)
  have hi := (actual_incidence_conditions 10 hn hG he hna hns P).2.2.2
  rw [hz, heq] at hdiv
  exact h _ hr hi t ht (realized_choice ht') hdiv

set_option maxHeartbeats 18000000
set_option maxRecDepth 16384

private theorem seventeen_42840 : ForcedInverter 42840 17 2520 4 35 36 := by decide +kernel

theorem simple_42840_eq_zero : gWith (fun G => IsSimpleGroup G) 42840 = 0 := by
  exact multiple_zero (k := 4) (by decide) (by decide) (by decide) (by decide) rfl (by decide)
    seventeen_42840 (by decide) rfl (by decide) (by decide +kernel)

private theorem forty_one_63960 : ForcedInverter 63960 41 1560 2 0 0 := by decide +kernel

private theorem five_63960 : oddCentralizers 63960 5 12792 := by decide +kernel

private theorem no_column :
    multipleMoments 63960 41 2 20 (fun u => decide (5 ∣ u)) = false := by decide +kernel

theorem simple_63960_eq_zero : gWith (fun G => IsSimpleGroup G) 63960 = 0 := by
  classical
  apply simple_count_zero_of_false (by decide) (by decide)
  intro G _ _ _ hG hns
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 41) := ⟨by decide⟩
  have hall := forty_one_63960.normalizer (by decide) (by decide) rfl (by decide) hG hns
  have rows := moment_rows_of_normalizer (p := 41) (t := 2) hG hns (by decide) (by decide)
    hall (fun u => decide (5 ∣ u)) (fun z hz => decide_eq_true
      (five_63960.dvd_class (by decide) (by decide) rfl (by decide) hG hns z hz))
  have h := rows.multiple (k := 20) (by decide) rfl (by decide)
    (degree_sum hG) degree_one (degree_mem hG (by decide) hns)
  exact Bool.false_ne_true (no_column.symm.trans h)

end Erdos1160.CharacterRows

/-- info: 'Erdos1160.CharacterRows.simple_42840_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CharacterRows.simple_42840_eq_zero

/-- info: 'Erdos1160.CharacterRows.simple_63960_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CharacterRows.simple_63960_eq_zero
