module

public import Erdos1160.External.Burnside.Burnside
public import Erdos1160.MiddleRangeAssembly
public import Erdos1160.OddElementaryRelatorFiberCount
public import Erdos1160.PrimeCofactor
public import Erdos1160.SmallNonmaximalPrimePowers

/-!
# Nonsolvable odd-order counts in the finite comparison

The solvable recurrence leaves a fixed part of the mixed odd envelope for
nonsolvable classes. Solvability removes all odd orders with at most two
prime divisors and those whose nonmaximal prime factors each have exponent
at most two. The same criteria apply after removing a forced normal Sylow
subgroup of prime order.
-/

@[expose] public section

namespace Erdos1160

/-- Every group whose order has at most two distinct prime divisors is solvable. -/
theorem isSolvable_of_primeFactors_card_le_two (G : FiniteGrp.{0})
    (hcard : (Nat.card G).primeFactors.card ≤ 2) : Group.IsSolvable G := by
  let n := Nat.card G
  have hn : n ≠ 0 := Nat.card_pos.ne'
  have hprod := Nat.prod_primeFactors_pow_factorization hn
  change n.primeFactors.card ≤ 2 at hcard
  rcases (show n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 by omega)
    with h | h | h
  · have horder : Nat.card G = 1 := by
      simpa only [Finset.card_eq_zero.mp h, Finset.prod_empty] using hprod
    let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp horder).1
    infer_instance
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
    have hmem : p ∈ n.primeFactors := by rw [hp]; simp
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hmem⟩
    exact burnside_solvable (p := p) (q := p) (a := n.factorization p) (b := 0)
      (by simpa only [hp, Finset.prod_singleton, pow_zero, mul_one] using hprod)
  · obtain ⟨p, q, hpq, hset⟩ := Finset.card_eq_two.mp h
    have hp : p ∈ n.primeFactors := by rw [hset]; simp
    have hq : q ∈ n.primeFactors := by rw [hset]; simp
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    let : Fact q.Prime := ⟨Nat.prime_of_mem_primeFactors hq⟩
    have hnot : p ∉ ({q} : Finset ℕ) := by simpa only [Finset.mem_singleton] using hpq
    exact burnside_solvable (p := p) (q := q) (a := n.factorization p) (b := n.factorization q)
      (by simpa only [hset, Finset.prod_insert hnot, Finset.prod_singleton] using hprod)

/-- No nonsolvable classes contribute at an order with at most two prime divisors. -/
theorem gWith_nonsolvable_eq_zero_of_primeFactors_card_le_two {n : ℕ}
    (hcard : n.primeFactors.card ≤ 2) : gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  have hempty : {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hnon⟩
    exact hnon (isSolvable_of_primeFactors_card_le_two G (hG.symm ▸ hcard))
  simp [gWith, hempty]

/-- Two arithmetic solvability criteria for odd orders, closed under
removing a forced normal Sylow subgroup of prime order. -/
inductive OddOrderSolvabilityCriterion : ℕ → Prop
  | smallNonmaximal {n : ℕ} (h : HasSmallNonmaximalPrimePowers n) : OddOrderSolvabilityCriterion n
  | twoPrimes {n : ℕ} (h : n.primeFactors.card ≤ 2) : OddOrderSolvabilityCriterion n
  | normalPrime {p m : ℕ} (hp : p.Prime) (hcop : p.Coprime m)
      (hcount : ∀ d : ℕ, d ∣ m → d ≡ 1 [MOD p] → d = 1)
      (hm : OddOrderSolvabilityCriterion m) : OddOrderSolvabilityCriterion (p * m)

/-- Every group of odd order satisfying the arithmetic criterion is solvable. -/
theorem isSolvable_of_oddOrderSolvabilityCriterion {n : ℕ} (h : OddOrderSolvabilityCriterion n) :
    Odd n → ∀ G : FiniteGrp.{0}, Nat.card G = n → Group.IsSolvable G := by
  induction h with
  | smallNonmaximal hsmall =>
    intro ho G hG
    exact isSolvable_of_small_nonmaximal_prime_powers G (hG.symm ▸ ho) (hG.symm ▸ hsmall)
  | twoPrimes hcard =>
    intro _ G hG
    exact isSolvable_of_primeFactors_card_le_two G (hG.symm ▸ hcard)
  | @normalPrime p m hp hcop hcount _ ih =>
    intro ho G hG
    obtain ⟨N, hnormal, hN⟩ := exists_normal_prime_of_unique_sylow_count hp hcop hcount hG
    let : N.Normal := hnormal
    let : Fact p.Prime := ⟨hp⟩
    let : IsMulCommutative N := (isCyclic_of_prime_card hN).isMulCommutative
    have hindex : N.index = m := Nat.eq_of_mul_eq_mul_left hp.pos
      (by simpa only [hN, hG] using N.card_mul_index)
    let : Group.IsSolvable (G ⧸ N) := ih (Nat.odd_mul.mp ho).2 (FiniteGrp.of (G ⧸ N))
      (N.index_eq_card.symm.trans hindex)
    exact Group.isSolvable_of_subgroup_quotient N

/-- The arithmetic criterion excludes nonsolvable groups from this odd order. -/
theorem gWith_nonsolvable_eq_zero_of_oddOrderSolvabilityCriterion {n : ℕ}
    (ho : Odd n) (h : OddOrderSolvabilityCriterion n) : gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  have hempty : {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hnon⟩
    exact hnon (isSolvable_of_oddOrderSolvabilityCriterion h ho G hG)
  simp [gWith, hempty]

/-- The remaining nonsolvable odd classes use at most one fortieth of
the envelope at each order below `2 ^ T`. -/
def FiniteNonsolvableOddCountBound (T : ℕ) : Prop :=
  ∀ n : ℕ, 1 < n → n < 2 ^ T → Odd n → ¬ OddOrderSolvabilityCriterion n →
    (gWith (fun G => ¬ Group.IsSolvable G) n : ℝ) ≤ (1 / 40 : ℝ) * (2 : ℝ) ^ oddOrderMassEnvelope n

/-- The verified solvable count and the finite allowance for nonsolvable
classes give the full mixed odd count envelope below `2 ^ T`. -/
theorem mixedOddOrderCountBoundBelow_of_nonsolvable_counts {T : ℕ}
    (h : FiniteNonsolvableOddCountBound T) : MixedOddOrderCountBoundBelow T := by
  have hrec : OddSolvableExtensionRecurrence := by
    apply oddSolvableExtensionRecurrence_of_fibers
    intro p r Q hp hp2 hr ho hsolv
    exact (oddElementaryRelatorFiberBound p r Q hp hp2 hr ho hsolv).trans
      (oddElementaryRelatorWeight_le_exp ho hp hp2)
  intro n hn hnT ho _
  have hsolv := odd_solvable_count_le_envelope_fraction hrec hn ho
  have hnonsolv : (gWith (fun G => ¬ Group.IsSolvable G) n : ℝ) ≤
      (1 / 40 : ℝ) * (2 : ℝ) ^ oddOrderMassEnvelope n := by
    by_cases hcriterion : OddOrderSolvabilityCriterion n
    · rw [gWith_nonsolvable_eq_zero_of_oddOrderSolvabilityCriterion ho hcriterion, Nat.cast_zero]
      positivity
    · exact h n hn hnT ho hcriterion
  change (g n : ℝ) ≤ (2 : ℝ) ^ oddOrderMassEnvelope n
  rw [g_eq_solvable_add_nonsolvable n, Nat.cast_add]
  linarith only [hsolv, hnonsolv]

/-- The finite cumulative comparison through exponent 330 uses only the
remaining count of nonsolvable odd groups below `2 ^ 330`. -/
theorem finiteCumulative_331_of_nonsolvable_odd_counts {M C : ℕ}
    (hhorn : HornCounts) (hternary : TernaryPowerCountRemainder) (hodd : FiniteNonsolvableOddCountBound 330)
    (hmid : MiddleCountBounds) (hpower : PowerUpperBound M C)
    (hC : 64 * C * max 49 M < 2 ^ (max 49 M - 1)) (hU : TwoGroupCountsBelow (M - 1))
    (hlate : FiniteMixedEvenResidualBound) : FiniteCumulative 331 := by
  have hpowers : OddPrimePowerHigmanBound := oddPrimePowerHigmanBound_of_ternary_remainder hternary
  have hodd' := mixedOddOrderCountBoundBelow_of_nonsolvable_counts hodd
  have hearly := finiteCumulative_49_of_finite_odd_envelope (by decide) hhorn hpowers hodd' hmid
  exact finiteCumulative_331_of_truncated_power_table_and_finite_odd_envelope
    hearly hpower hC hU hpowers hodd' hlate

end Erdos1160

/-- info: 'Erdos1160.gWith_nonsolvable_eq_zero_of_primeFactors_card_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nonsolvable_eq_zero_of_primeFactors_card_le_two

/-- info: 'Erdos1160.gWith_nonsolvable_eq_zero_of_oddOrderSolvabilityCriterion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_nonsolvable_eq_zero_of_oddOrderSolvabilityCriterion

/-- info: 'Erdos1160.finiteCumulative_331_of_nonsolvable_odd_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteCumulative_331_of_nonsolvable_odd_counts
