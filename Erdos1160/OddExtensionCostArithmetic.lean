module

public import Erdos1160.OddExtensionFibers

/-!
# Comparing extension relator counts with the odd-order budget

The cost for a quotient with `a` factors of the kernel prime and `z`
other prime factors is `p ^ (a*r*(a+r)/2 + r^2*z)`. The logarithmic
masses dominate this bound using the separate lower logarithms for three
and the other odd primes.
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The exponent of the prime in the elementary abelian extension count. -/
noncomputable def oddElementaryRelatorExponent (q p r : ℕ) : ℝ :=
  let a := (q.factorization p : ℝ)
  let z := (∑ t ∈ q.primeFactors.erase p, q.factorization t : ℕ)
  a * r * (a + r) / 2 + (r : ℝ) ^ 2 * z

private theorem oddOrderOtherMass_eq_sum (q : ℕ) :
    oddOrderOtherMass q =
      ∑ t ∈ q.primeFactors.erase 3, (q.factorization t : ℝ) * Real.logb 2 t := by
  unfold oddOrderOtherMass
  rw [Real.logb_nat_eq_sum_factorization, Nat.factorization_ordCompl, Finsupp.sum, Finsupp.support_erase]
  apply sum_congr rfl
  intro t ht
  rw [Finsupp.erase_ne (ne_of_mem_erase ht)]

private theorem logFiveLower_le_of_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    oddOrderLogFiveLower ≤ Real.logb 2 p := by
  have hp5 : 5 ≤ p := by
    by_contra h
    have h4 : p = 4 := by have := hp.two_le; omega
    exact (by decide : ¬ Nat.Prime 4) (h4 ▸ hp)
  exact oddOrderLogFiveLower_lt_logb.le.trans
    (Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hp5))

private theorem sum_logFiveLower_le {q : ℕ} (hq : Odd q) {s : Finset ℕ}
    (hs : s ⊆ q.primeFactors.erase 3) :
    oddOrderLogFiveLower * (∑ t ∈ s, (q.factorization t : ℝ)) ≤
      ∑ t ∈ s, (q.factorization t : ℝ) * Real.logb 2 t := by
  rw [mul_sum]
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp3, hmem⟩ := mem_erase.mp (hs hp)
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hmem
  have hp2 : p ≠ 2 := fun h => hq.not_two_dvd_nat (h ▸ hdvd)
  rw [mul_comm oddOrderLogFiveLower]
  exact mul_le_mul_of_nonneg_left (logFiveLower_le_of_prime hprime hp2 hp3) (by positivity)

private theorem same_prime_relator_cost_le {L L₀ a r : ℝ} (hL₀ : 0 < L₀) (hL : L₀ ≤ L)
    (ha : 0 ≤ a) (hr : 0 ≤ r) :
    L * (a * r * (a + r) / 2) ≤ (r * L) * (a * L) * (r * L + a * L) / (2 * L₀ ^ 2) := by
  have hLpos := hL₀.trans_le hL
  apply (le_div_iff₀ (by positivity : 0 < 2 * L₀ ^ 2)).mpr
  calc
    _ ≤ L * (a * r * (a + r) / 2) * (2 * L ^ 2) := by gcongr
    _ = _ := by ring

private theorem other_prime_relator_cost_le {L L₀ K r z V : ℝ} (hL₀ : 0 < L₀)
    (hK : 0 < K) (hL : L₀ ≤ L) (hz : 0 ≤ z) (hV : K * z ≤ V) :
    L * (r ^ 2 * z) ≤ (r * L) ^ 2 * V / (L₀ * K) := by
  have hLpos := hL₀.trans_le hL
  have hV₀ : 0 ≤ V := (mul_nonneg hK.le hz).trans hV
  apply (le_div_iff₀ (by positivity : 0 < L₀ * K)).mpr
  calc
    _ = (r ^ 2 * L) * L₀ * (K * z) := by ring
    _ ≤ (r ^ 2 * L) * L * V := by gcongr
    _ = _ := by ring

private theorem mass_add_erase {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (s : Finset α) (p : α) (f : α → β) (hzero : p ∉ s → f p = 0) :
    ∑ t ∈ s, f t = f p + ∑ t ∈ s.erase p, f t := by
  by_cases hp : p ∈ s
  · exact (add_sum_erase _ _ hp).symm
  · rw [erase_eq_of_notMem hp, hzero hp, zero_add]

/-- The extension exponent from counting actions and relators is within
the logarithmic allowance used by the odd-order recurrence. -/
theorem oddElementaryRelatorExponent_log_le {q p r : ℕ} (hq : Odd q)
    (hp : p.Prime) (hp2 : p ≠ 2) :
    Real.logb 2 p * oddElementaryRelatorExponent q p r ≤ oddOrderExtensionCost q p r := by
  classical
  let L := Real.logb 2 p
  let a := (q.factorization p : ℝ)
  let x := (r : ℝ) * L
  let U := oddOrderThreeMass q
  let V := oddOrderOtherMass q
  have hL₃ : 0 < oddOrderLogThreeLower := by norm_num [oddOrderLogThreeLower]
  have hL₅ : 0 < oddOrderLogFiveLower := by norm_num [oddOrderLogFiveLower]
  by_cases hp3 : p = 3
  · subst p
    let z := ∑ t ∈ q.primeFactors.erase 3, (q.factorization t : ℝ)
    have hlog : oddOrderLogThreeLower ≤ L := oddOrderLogThreeLower_lt_logb.le
    have hV : oddOrderLogFiveLower * z ≤ V := by
      exact (sum_logFiveLower_le hq Subset.rfl).trans_eq (oddOrderOtherMass_eq_sum q).symm
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hz : 0 ≤ z := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hA := same_prime_relator_cost_le (r := (r : ℝ)) hL₃ hlog ha (by positivity)
    have hB := other_prime_relator_cost_le (r := (r : ℝ)) hL₃ hL₅ hlog hz hV
    unfold oddElementaryRelatorExponent oddOrderExtensionCost
    push_cast
    change L * (a * r * (a + r) / 2 + (r : ℝ) ^ 2 * z) ≤ _
    simpa [U, V, L, a, x, oddOrderThreeMass, mul_add, add_assoc] using add_le_add hA hB
  · let y := a * L
    let s := (q.primeFactors.erase 3).erase p
    let z := ∑ t ∈ s, (q.factorization t : ℝ)
    let a₃ := (q.factorization 3 : ℝ)
    have hlog : oddOrderLogFiveLower ≤ L := logFiveLower_le_of_prime hp hp2 hp3
    have hz : 0 ≤ z := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hnot {t : ℕ} (ht : t ∉ q.primeFactors) : q.factorization t = 0 :=
      Finsupp.notMem_support_iff.mp ht
    have hVeq : V = y + ∑ t ∈ s, (q.factorization t : ℝ) * Real.logb 2 t := by
      change oddOrderOtherMass q = _
      rw [oddOrderOtherMass_eq_sum]
      exact mass_add_erase _ p _ (fun h => by
        rw [hnot (fun hp => h (mem_erase.mpr ⟨hp3, hp⟩)), Nat.cast_zero, zero_mul])
    have hV : oddOrderLogFiveLower * z ≤ V - y := by
      have h := sum_logFiveLower_le hq
        (erase_subset p (q.primeFactors.erase 3) : s ⊆ q.primeFactors.erase 3)
      change oddOrderLogFiveLower * z ≤ ∑ t ∈ s, (q.factorization t : ℝ) * Real.logb 2 t at h
      linarith only [h, hVeq]
    have hU : oddOrderLogThreeLower * a₃ ≤ U :=
      mul_le_mul_of_nonneg_right oddOrderLogThreeLower_lt_logb.le (by dsimp [a₃]; positivity) |>.trans_eq (mul_comm _ _)
    have hzsum : (∑ t ∈ q.primeFactors.erase p, (q.factorization t : ℝ)) = a₃ + z := by
      change (∑ t ∈ q.primeFactors.erase p, (q.factorization t : ℝ)) =
        a₃ + ∑ t ∈ (q.primeFactors.erase 3).erase p, (q.factorization t : ℝ)
      have herase : (q.primeFactors.erase 3).erase p = (q.primeFactors.erase p).erase 3 := by
        ext t
        simp only [mem_erase]
        tauto
      rw [herase]
      exact mass_add_erase _ 3 _ (fun h => by
        rw [hnot (fun h3 => h (mem_erase.mpr ⟨fun he => hp3 he.symm, h3⟩)), Nat.cast_zero])
    have hA := same_prime_relator_cost_le (a := a) (r := (r : ℝ)) hL₅ hlog
      (by dsimp [a]; positivity) (by positivity)
    have hB := other_prime_relator_cost_le (r := (r : ℝ)) hL₅ hL₅ hlog hz hV
    have hC := other_prime_relator_cost_le (r := (r : ℝ)) hL₅ hL₃ hlog
      (by dsimp [a₃]; positivity) hU
    unfold oddElementaryRelatorExponent oddOrderExtensionCost
    push_cast
    rw [hzsum]
    simp only [ite_eq_right hp3, L, a, y, U, V] at hA hB hC ⊢
    have heq : oddOrderLogFiveLower * oddOrderLogThreeLower =
        oddOrderLogThreeLower * oddOrderLogFiveLower := mul_comm _ _
    rw [← pow_two oddOrderLogFiveLower] at hB
    rw [heq] at hC
    nlinarith only [hA, hB, hC]

/-- The count written as a power of the kernel prime is within the
base-two allowance of the odd-order recurrence. -/
theorem oddElementaryRelatorWeight_le_exp {q p r : ℕ} (hq : Odd q)
    (hp : p.Prime) (hp2 : p ≠ 2) :
    (p : ℝ) ^ oddElementaryRelatorExponent q p r ≤ (2 : ℝ) ^ oddOrderExtensionCost q p r := by
  calc
    _ = (2 : ℝ) ^ (Real.logb 2 p * oddElementaryRelatorExponent q p r) := by
      rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hp.pos)]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (oddElementaryRelatorExponent_log_le hq hp hp2)

/-- The fixed-quotient estimate in terms of relator counts gives the
mixed odd-order envelope under odd-order solvability. -/
theorem mixedOddOrderCountBound_of_relator_fibers
    (hsolvable : ∀ G : FiniteGrp.{0}, Odd (Nat.card G) → Group.IsSolvable G)
    (hcount : ∀ (p r : ℕ) (Q : FiniteGrp.{0}), p.Prime → p ≠ 2 → 0 < r →
      Odd (Nat.card Q) → Group.IsSolvable Q →
        (gWith (fun E => Nonempty (GroupExtension (ElementaryAbelianCoordinates p r) E Q))
          (p ^ r * Nat.card Q) : ℝ) ≤ (p : ℝ) ^ oddElementaryRelatorExponent (Nat.card Q) p r) :
    MixedOddOrderCountBound := by
  refine mixedOddOrderCountBound_of_extension_fibers hsolvable ?_
  intro p r Q hp hp2 hr ho hsolv
  exact (hcount p r Q hp hp2 hr ho hsolv).trans (oddElementaryRelatorWeight_le_exp ho hp hp2)

end Erdos1160

/-- info: 'Erdos1160.oddElementaryRelatorWeight_le_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.oddElementaryRelatorWeight_le_exp

/-- info: 'Erdos1160.mixedOddOrderCountBound_of_relator_fibers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mixedOddOrderCountBound_of_relator_fibers
