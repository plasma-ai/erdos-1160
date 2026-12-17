module

public import Erdos1160.SeedThirteenEvenLedgerDivisors0
public import Erdos1160.SeedThirteenEvenLedgerDivisors1
public import Erdos1160.SeedThirteenEvenLedgerDivisors2
public import Erdos1160.SeedThirteenEvenLedgerDivisors3
public import Erdos1160.SeedThirteenEvenLedgerDivisors4
public import Erdos1160.SeedThirteenEvenLedgerDivisors5
public import Erdos1160.SeedThirteenEvenLedgerDivisors6
public import Erdos1160.SeedThirteenEvenLedgerDivisors7

public section

open Finset

namespace Erdos1160.SeedThirteen

private theorem excluded_disjoint {n : ℕ} (hn : n ∈ excludedEvenOrders) :
    n ∉ nonsolvableResidual := by
  simp only [excludedEvenOrders, mem_union, or_assoc] at hn
  apply not_mem_nonsolvableResidual_of_excludedDivisorsCertificate
  rcases hn with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact excludedDivisorCertificates0 n h0
  · exact excludedDivisorCertificates1 n h1
  · exact excludedDivisorCertificates2 n h2
  · exact excludedDivisorCertificates3 n h3
  · exact excludedDivisorCertificates4 n h4
  · exact excludedDivisorCertificates5 n h5
  · exact excludedDivisorCertificates6 n h6
  · exact excludedDivisorCertificates7 n h7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
private theorem even_primeResidual_partition :
    ∀ n ∈ primeResidualOrders, Even n →
      n ∈ transferZeroOrders ∨ n ∈ singleSixtyOrders ∨ n ∈ evenNonsolvableBlock ∨
      n ∈ incidenceOrders ∨ n ∈ openEvenNonsolvableOrders ∨ n ∈ excludedEvenOrders := by
  decide +kernel

/-- All remaining even nonsolvable orders lie in the explicit list of 51 orders. -/
theorem remaining_even_nonsolvable_subset :
    ((remainingNonsolvableOrders.filter Even \ evenNonsolvableBlock) \ incidenceOrders) ⊆
      openEvenNonsolvableOrders := by
  intro n hn
  obtain ⟨hn, hi⟩ := mem_sdiff.mp hn
  obtain ⟨hn, hb⟩ := mem_sdiff.mp hn
  obtain ⟨hn, he⟩ := mem_filter.mp hn
  obtain ⟨hn, hs⟩ := mem_sdiff.mp hn
  obtain ⟨hn, ht⟩ := mem_sdiff.mp hn
  have hr := residual_subset_primeResidualOrders (mem_filter.mp hn).1
  rcases even_primeResidual_partition n hr he with h | h | h | h | h | h
  · exact (ht h).elim
  · exact (hs h).elim
  · exact (hb h).elim
  · exact (hi h).elim
  · exact h
  · exact (excluded_disjoint h hn).elim

theorem nonsolvable_sum_le_openEvenNonsolvableOrders :
    ∑ n ∈ remainingNonsolvableOrders.filter Even, gWith (fun G => ¬ Group.IsSolvable G) n ≤
      (∑ n ∈ openEvenNonsolvableOrders, gWith (fun G => ¬ Group.IsSolvable G) n) +
        3200630441494608 := by
  let R := remainingNonsolvableOrders.filter Even
  let F (n : ℕ) := gWith (fun G => ¬ Group.IsSolvable G) n
  have h₁ := nonsolvable_sum_le_after_evenNonsolvableBlock R
  have h₂ := nonsolvable_sum_le_after_incidenceOrders (R \ evenNonsolvableBlock)
  have h₃ := sum_le_sum_of_subset (f := F) remaining_even_nonsolvable_subset
  change (∑ n ∈ R, F n) ≤ (∑ n ∈ R \ evenNonsolvableBlock, F n) + _ at h₁
  change (∑ n ∈ R \ evenNonsolvableBlock, F n) ≤
    (∑ n ∈ (R \ evenNonsolvableBlock) \ incidenceOrders, F n) + _ at h₂
  change (∑ n ∈ (R \ evenNonsolvableBlock) \ incidenceOrders, F n) ≤
    (∑ n ∈ openEvenNonsolvableOrders, F n) at h₃
  change (∑ n ∈ R, F n) ≤ (∑ n ∈ openEvenNonsolvableOrders, F n) + _
  omega

end Erdos1160.SeedThirteen
