module

public import Erdos1160.LinkedSylowNormalizerIncidence
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.PrimeSylowElements
import Mathlib.Data.Finset.NatDivisors

/-! # Excluding a simple group of order 31020 by counting elements of three prime orders -/

public section

open Finset
open scoped Pointwise
namespace Erdos1160.SeedFifteen

private theorem divisors_eq_factor_product (n : ℕ) (hn : n ≠ 0) :
    n.divisors = (n.primeFactorsList.map Nat.divisors).prod := by
  rw [← List.nat_divisors_prod, Nat.prod_primeFactorsList hn]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem false_of_simple_order31020 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 31020)
    (hns : ¬ Group.IsSolvable G) : False := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 47) := ⟨by decide⟩
  have i3 (P : Sylow 3 G) := actual_incidence_conditions 0 (by decide : 2 < 31020) hG
    (by decide : 31020 = 3 * 10340) (by decide) hns P
  have i5 (P : Sylow 5 G) := actual_incidence_conditions 0 (by decide : 2 < 31020) hG
    (by decide : 31020 = 5 * 6204) (by decide) hns P
  have i11 (P : Sylow 11 G) := actual_incidence_conditions 0 (by decide : 2 < 31020) hG
    (by decide : 31020 = 11 * 2820) (by decide) hns P
  have i47 (P : Sylow 47 G) := actual_incidence_conditions 0 (by decide : 2 < 31020) hG
    (by decide : 31020 = 47 * 660) (by decide) hns P
  have test3 : ∀ r ∈ (10340 : ℕ).divisors,
    primeSylowIncidenceConditions 0 31020 3 r → r ∈ ({55, 94, 235, 517, 5170} : Finset ℕ) := by
    rw [divisors_eq_factor_product 10340 (by decide)]
    decide +kernel
  have h3 := test3 _ (i3 default).2.2.1 (i3 default).2.2.2
  have test5 : ∀ r ∈ (6204 : ℕ).divisors,
    primeSylowIncidenceConditions 0 31020 5 r → r ∈ ({66, 141, 1551} : Finset ℕ) := by
    rw [divisors_eq_factor_product 6204 (by decide)]
    decide +kernel
  have h5 := test5 _ (i5 default).2.2.1 (i5 default).2.2.2
  have test11 : ∀ r ∈ (2820 : ℕ).divisors,
    primeSylowIncidenceConditions 0 31020 11 r → r ∈ ({188, 705} : Finset ℕ) := by
    rw [divisors_eq_factor_product 2820 (by decide)]
    decide +kernel
  have h11 := test11 _ (i11 default).2.2.1 (i11 default).2.2.2
  have test47 : ∀ r ∈ (660 : ℕ).divisors,
    primeSylowIncidenceConditions 0 31020 47 r → r = 330 := by
    rw [divisors_eq_factor_product 660 (by decide)]
    decide +kernel
  have h47 := test47 _ (i47 default).2.2.1 (i47 default).2.2.2
  have l47_3 := linkedSylowIncidence_of_actual (fun P => (i47 P).1) (fun P => (i47 P).2.1)
    (default : Sylow 3 G) (i3 default).1 (i3 default).2.1
  have l5_3 := linkedSylowIncidence_of_actual (fun P => (i5 P).1) (fun P => (i5 P).2.1)
    (default : Sylow 3 G) (i3 default).1 (i3 default).2.1
  have l3_11 := linkedSylowIncidence_of_actual (fun P => (i3 P).1) (fun P => (i3 P).2.1)
    (default : Sylow 11 G) (i11 default).1 (i11 default).2.1
  have l11_3 := linkedSylowIncidence_of_actual (fun P => (i11 P).1) (fun P => (i11 P).2.1)
    (default : Sylow 3 G) (i3 default).1 (i3 default).2.1
  rw [h47] at l47_3
  have ht : ∀ a ∈ ({55, 94, 235, 517, 5170} : Finset ℕ), ∀ b ∈ ({66, 141, 1551} : Finset ℕ),
      ∀ c ∈ ({188, 705} : Finset ℕ), linkedSylowIncidence 31020 47 3 330 a →
      linkedSylowIncidence 31020 5 3 b a → linkedSylowIncidence 31020 3 11 a c →
      linkedSylowIncidence 31020 11 3 c a → a = 5170 ∧ c = 705 := by decide +kernel
  obtain ⟨ha, hc⟩ := ht _ h3 _ h5 _ h11 l47_3 l5_3 l3_11 l11_3
  have hcount := Nat.add_le_add (sylow_card_mul_pred_le_card_orderOf (fun P => (i3 P).1))
    (Nat.add_le_add (sylow_card_mul_pred_le_card_orderOf (fun P => (i11 P).1))
      (sylow_card_mul_pred_le_card_orderOf (fun P => (i47 P).1)))
  rw [ha, hc, h47] at hcount
  classical
  let : Fintype G := Fintype.ofFinite _
  let f (p : ℕ) := Nat.card {x : G // orderOf x = p}
  have htotal : f 3 + (f 11 + f 47) ≤ Nat.card G := calc
    _ = ∑ p ∈ ({3, 11, 47} : Finset ℕ), f p := by norm_num [sum_insert]
    _ ≤ Nat.card G := by
      simp only [f, Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [sum_card_fiberwise_eq_card_filter]
      exact (card_le_card (filter_subset ..)).trans_eq card_univ
  have htoo : 32570 ≤ Nat.card G := hcount.trans htotal
  omega

/-- The Sylow counts would give at least 32570 elements of orders 3, 11 and 47. -/
theorem gWith_order31020_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 31020 = 0 := by
  change (classesWith (fun G => IsSimpleGroup G) 31020).ncard = 0
  rw [Set.ncard_eq_zero (classesWith_finite _ _)]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨G, ⟨hG, hi⟩, rfl⟩
  let : IsSimpleGroup G := hi
  have hns : ¬ Group.IsSolvable G := by
    intro h
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
    have hd := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ (by decide : 2 ∣ 31020))
    rw [hG] at hd
    omega
  exact false_of_simple_order31020 G hG hns

end Erdos1160.SeedFifteen

/-- info: 'Erdos1160.SeedFifteen.gWith_order31020_simple_eq_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFifteen.gWith_order31020_simple_eq_zero
