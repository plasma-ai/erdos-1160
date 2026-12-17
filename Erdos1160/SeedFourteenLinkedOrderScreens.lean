module

public import Erdos1160.LinkedSylowNormalizerIncidence
import all Erdos1160.PrimeSylowNormalizerIncidence

/-! # Linked Sylow counts at orders 13200 and 13440 -/

@[expose] public section

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

local instance linkedOrderPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance linkedOrderPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance linkedOrderPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance linkedOrderPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Both prime Sylow normalizers have index 100 in a nonsolvable simple group of order 13200. -/
theorem order13200_sylow_three_eleven_counts (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 13200) (hns : ¬ Group.IsSolvable G) :
    Nat.card (Sylow 3 G) = 100 ∧ Nat.card (Sylow 11 G) = 100 := by
  let P : Sylow 3 G := default
  let Q : Sylow 11 G := default
  have h₃ (P : Sylow 3 G) := actual_incidence_conditions 5 (by decide : 2 < 13200) hG
    (by decide : 13200 = 3 * 4400) (by decide) hns P
  have h₁₁ (Q : Sylow 11 G) := actual_incidence_conditions 5 (by decide : 2 < 13200) hG
    (by decide : 13200 = 11 * 1200) (by decide) hns Q
  have h₃₁₁ := linkedSylowIncidence_of_actual (fun P => (h₃ P).1) (fun P => (h₃ P).2.1)
    Q (h₁₁ Q).1 (h₁₁ Q).2.1
  have h₁₁₃ := linkedSylowIncidence_of_actual (fun Q => (h₁₁ Q).1) (fun Q => (h₁₁ Q).2.1)
    P (h₃ P).1 (h₃ P).2.1
  have ht : ∀ r ∈ (4400 : ℕ).divisors, primeSylowIncidenceConditions 5 13200 3 r →
      ∀ s ∈ (1200 : ℕ).divisors, primeSylowIncidenceConditions 5 13200 11 s →
      linkedSylowIncidence 13200 3 11 r s → linkedSylowIncidence 13200 11 3 s r →
      r = 100 ∧ s = 100 := by
    decide +kernel
  exact ht _ (h₃ P).2.2.1 (h₃ P).2.2.2 _ (h₁₁ Q).2.2.1 (h₁₁ Q).2.2.2 h₃₁₁ h₁₁₃

/-- The three prime Sylow counts at order 13440 satisfy the linked normalizer tests. -/
theorem order13440_sylow_three_five_seven_counts (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 13440) (hns : ¬ Group.IsSolvable G) :
    (Nat.card (Sylow 3 G) = 70 ∨ Nat.card (Sylow 3 G) = 280 ∨ Nat.card (Sylow 3 G) = 1120) ∧
      Nat.card (Sylow 5 G) = 336 ∧
      (Nat.card (Sylow 7 G) = 120 ∨ Nat.card (Sylow 7 G) = 960) := by
  let P : Sylow 3 G := default
  let Q : Sylow 5 G := default
  let R : Sylow 7 G := default
  have h₃ (P : Sylow 3 G) := actual_incidence_conditions 5 (by decide : 2 < 13440) hG
    (by decide : 13440 = 3 * 4480) (by decide) hns P
  have h₅ (Q : Sylow 5 G) := actual_incidence_conditions 5 (by decide : 2 < 13440) hG
    (by decide : 13440 = 5 * 2688) (by decide) hns Q
  have h₇ (R : Sylow 7 G) := actual_incidence_conditions 5 (by decide : 2 < 13440) hG
    (by decide : 13440 = 7 * 1920) (by decide) hns R
  have h₃₅ := linkedSylowIncidence_of_actual (fun P => (h₃ P).1) (fun P => (h₃ P).2.1)
    Q (h₅ Q).1 (h₅ Q).2.1
  have h₅₃ := linkedSylowIncidence_of_actual (fun Q => (h₅ Q).1) (fun Q => (h₅ Q).2.1)
    P (h₃ P).1 (h₃ P).2.1
  have h₃₇ := linkedSylowIncidence_of_actual (fun P => (h₃ P).1) (fun P => (h₃ P).2.1)
    R (h₇ R).1 (h₇ R).2.1
  have h₇₃ := linkedSylowIncidence_of_actual (fun R => (h₇ R).1) (fun R => (h₇ R).2.1)
    P (h₃ P).1 (h₃ P).2.1
  have h₅₇ := linkedSylowIncidence_of_actual (fun Q => (h₅ Q).1) (fun Q => (h₅ Q).2.1)
    R (h₇ R).1 (h₇ R).2.1
  have h₇₅ := linkedSylowIncidence_of_actual (fun R => (h₇ R).1) (fun R => (h₇ R).2.1)
    Q (h₅ Q).1 (h₅ Q).2.1
  have hr : Nat.card (Sylow 3 G) ∈ ((4480 : ℕ).divisors.filter
      (primeSylowIncidenceConditions 5 13440 3)) :=
    Finset.mem_filter.mpr ⟨(h₃ P).2.2.1, (h₃ P).2.2.2⟩
  have hs : Nat.card (Sylow 5 G) ∈ ((2688 : ℕ).divisors.filter
      (primeSylowIncidenceConditions 5 13440 5)) :=
    Finset.mem_filter.mpr ⟨(h₅ Q).2.2.1, (h₅ Q).2.2.2⟩
  have hw : Nat.card (Sylow 7 G) ∈ ((1920 : ℕ).divisors.filter
      (primeSylowIncidenceConditions 5 13440 7)) :=
    Finset.mem_filter.mpr ⟨(h₇ R).2.2.1, (h₇ R).2.2.2⟩
  have ht : ∀ r ∈ (4480 : ℕ).divisors.filter (primeSylowIncidenceConditions 5 13440 3),
      ∀ s ∈ (2688 : ℕ).divisors.filter (primeSylowIncidenceConditions 5 13440 5),
      ∀ t ∈ (1920 : ℕ).divisors.filter (primeSylowIncidenceConditions 5 13440 7),
      (linkedSylowIncidence 13440 3 5 r s ∧ linkedSylowIncidence 13440 5 3 s r) ∧
      (linkedSylowIncidence 13440 3 7 r t ∧ linkedSylowIncidence 13440 7 3 t r) ∧
      (linkedSylowIncidence 13440 5 7 s t ∧ linkedSylowIncidence 13440 7 5 t s) →
      (r = 70 ∨ r = 280 ∨ r = 1120) ∧ s = 336 ∧ (t = 120 ∨ t = 960) := by
    decide +kernel
  exact ht _ hr _ hs _ hw ⟨⟨h₃₅, h₅₃⟩, ⟨h₃₇, h₇₃⟩, ⟨h₅₇, h₇₅⟩⟩

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.order13200_sylow_three_eleven_counts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.order13200_sylow_three_eleven_counts

/-- info: 'Erdos1160.SeedFourteen.order13440_sylow_three_five_seven_counts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.order13440_sylow_three_five_seven_counts
