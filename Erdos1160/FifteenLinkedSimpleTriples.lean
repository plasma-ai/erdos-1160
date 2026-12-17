module

public import Erdos1160.LinkedSylowNormalizerIncidence
import all Erdos1160.PrimeSylowNormalizerIncidence
import Mathlib.Data.Finset.NatDivisors

/-! # Simple-group exclusions from three simultaneous Sylow counts -/

@[expose] public section

open Finset
open scoped Pointwise

namespace Erdos1160.SeedFifteen

private def FullLinkedTripleTest (n p q t : ℕ) : Prop :=
  ∀ r ∈ (n / p).divisors, primeSylowIncidenceConditions 0 n p r →
    ∀ s ∈ (n / q).divisors, primeSylowIncidenceConditions 0 n q s →
      ∀ u ∈ (n / t).divisors, primeSylowIncidenceConditions 0 n t u →
        linkedSylowIncidence n p q r s → linkedSylowIncidence n q p s r →
        linkedSylowIncidence n p t r u → linkedSylowIncidence n t p u r →
        linkedSylowIncidence n q t s u → ¬ linkedSylowIncidence n t q u s

private instance (n p q t : ℕ) : Decidable (FullLinkedTripleTest n p q t) := by
  unfold FullLinkedTripleTest
  infer_instance

private theorem simple_zero_of_linked_triple {n p q t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (ht : t.Prime) (hn : 2 < n) (heven : 2 ∣ n)
    (hdp : n = p * (n / p)) (hdq : n = q * (n / q)) (hdt : n = t * (n / t))
    (hpa : ¬ p ∣ n / p) (hqb : ¬ q ∣ n / q) (htc : ¬ t ∣ n / t)
    (hcert : FullLinkedTripleTest n p q t) : gWith (fun G => IsSimpleGroup G) n = 0 := by
  change (classesWith (fun G => IsSimpleGroup G) n).ncard = 0
  rw [Set.ncard_eq_zero (classesWith_finite _ n)]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨G, ⟨hg, hi⟩, rfl⟩
  let : IsSimpleGroup G := hi
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let : Fact t.Prime := ⟨ht⟩
  have hns : ¬ Group.IsSolvable G := by
    intro hs
    let : IsMulCommutative G := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
    have hprime : n.Prime := hg ▸ IsSimpleGroup.prime_card
    rcases (Nat.dvd_prime hprime).mp heven with h | h <;> omega
  let P : Sylow p G := default
  let Q : Sylow q G := default
  let T : Sylow t G := default
  have hP (S : Sylow p G) := actual_incidence_conditions 0 hn hg hdp hpa hns S
  have hQ (S : Sylow q G) := actual_incidence_conditions 0 hn hg hdq hqb hns S
  have hT (S : Sylow t G) := actual_incidence_conditions 0 hn hg hdt htc hns S
  have hpq := linkedSylowIncidence_of_actual (fun S => (hP S).1) (fun S => (hP S).2.1) Q (hQ Q).1 (hQ Q).2.1
  have hqp := linkedSylowIncidence_of_actual (fun S => (hQ S).1) (fun S => (hQ S).2.1) P (hP P).1 (hP P).2.1
  have hpt := linkedSylowIncidence_of_actual (fun S => (hP S).1) (fun S => (hP S).2.1) T (hT T).1 (hT T).2.1
  have htp := linkedSylowIncidence_of_actual (fun S => (hT S).1) (fun S => (hT S).2.1) P (hP P).1 (hP P).2.1
  have hqt := linkedSylowIncidence_of_actual (fun S => (hQ S).1) (fun S => (hQ S).2.1) T (hT T).1 (hT T).2.1
  have htq := linkedSylowIncidence_of_actual (fun S => (hT S).1) (fun S => (hT S).2.1) Q (hQ Q).1 (hQ Q).2.1
  exact hcert _ (hP P).2.2.1 (hP P).2.2.2
    _ (hQ Q).2.2.1 (hQ Q).2.2.2
    _ (hT T).2.2.1 (hT T).2.2.2 hpq hqp hpt htp hqt htq

private theorem divisors_eq_factor_product (n : ℕ) (hn : n ≠ 0) :
    n.divisors = (n.primeFactorsList.map Nat.divisors).prod := by
  rw [← List.nat_divisors_prod, Nat.prod_primeFactorsList hn]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem gWith_order24640_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 24640 = 0 := by
  refine simple_zero_of_linked_triple (p := 5) (q := 7) (t := 11)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  simp only [FullLinkedTripleTest, divisors_eq_factor_product (24640 / 5) (by decide),
    divisors_eq_factor_product (24640 / 7) (by decide),
    divisors_eq_factor_product (24640 / 11) (by decide)]
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem gWith_order30624_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 30624 = 0 := by
  refine simple_zero_of_linked_triple (p := 3) (q := 11) (t := 29)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
  simp only [FullLinkedTripleTest, divisors_eq_factor_product (30624 / 3) (by decide),
    divisors_eq_factor_product (30624 / 11) (by decide),
    divisors_eq_factor_product (30624 / 29) (by decide)]
  decide +kernel

end Erdos1160.SeedFifteen

/-- info: 'Erdos1160.SeedFifteen.gWith_order24640_simple_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFifteen.gWith_order24640_simple_eq_zero

/-- info: 'Erdos1160.SeedFifteen.gWith_order30624_simple_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFifteen.gWith_order30624_simple_eq_zero
