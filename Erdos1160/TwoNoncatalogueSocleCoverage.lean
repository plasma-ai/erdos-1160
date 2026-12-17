module

public import Erdos1160.TwoNoncatalogueSocleOrders
public import Erdos1160.Order29120FactorBalance

@[expose] public section

namespace Erdos1160

set_option exponentiation.threshold 30000
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Arbitrary products of the two noncatalogue orders fit the moving window,
including every outer quotient and every solvable-radical extension. -/
theorem not_unboundedNonsolvableSixFactorClass_of_order7920_or_29120_socle
    {G : FiniteGrp.{0}} {m n j : ℕ} (a : ℕ → ℕ) (Q : ℕ) (hm : 300000000 ≤ m)
    (hG : Nat.card G = n) (hnm : n < 2^m)
    (F : Fin (j+1) → FiniteGrp.{0}) [∀ i, IsSimpleGroup (F i)] (hN : ∀ i, ¬ IsMulCommutative (F i))
    (hD : HasRadicalFreeSocleType (∀ i, F i) (FiniteGrp.of (G ⧸ solvableRadical G)))
    (hF : ∀ i, Nat.card (F i) ∈ ({7920,29120} : Finset ℕ)) : ¬ unboundedNonsolvableSixFactorClass a Q m n G := by
  have hb : 30000 ≤ movingSocleFactorBits m := by unfold movingSocleFactorBits; omega
  have hc : ∀ s ∈ ({7920,29120} : Finset ℕ), 2 ∈ s.primeFactors ∧
      (sylowNormalizerDegree (s / 2^s.factorization 2) 2).factorial ^ (s.primeFactorsList.length-1) ≤ 2^30000 ∧
      s^s.primeFactorsList.length ≤ 2^30000 := by decide +kernel
  apply not_unboundedNonsolvableSixFactorClass_of_moving_factor_profile a Q (by omega) hG hnm F hN hD
  intro i
  obtain ⟨hp,hc,houter⟩ := hc _ (hF i)
  refine ⟨⟨(rankSylowNormalizerSimpleCensus_le_sylow hp).trans (hc.trans (Nat.pow_le_pow_right (by decide) hb)),
    houter.trans (Nat.pow_le_pow_right (by decide) hb)⟩,?_⟩
  rcases Finset.mem_insert.mp (hF i) with hs | hs
  · simpa only [pow_zero,one_mul] using factor_binary_charge_le_of_repeated_sylow (hN i) (repeated_sylow_binary_budget_7920 hs)
  · exact factor_binary_charge_le_square_order29120 (Finset.mem_singleton.mp hs) (hN i)

end Erdos1160

/-- info: 'Erdos1160.not_unboundedNonsolvableSixFactorClass_of_order7920_or_29120_socle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.not_unboundedNonsolvableSixFactorClass_of_order7920_or_29120_socle
