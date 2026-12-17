module

public import Erdos1160.SeedThirteenProperSimpleLedger
public import Erdos1160.Order7200TwoSimpleFactors

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def simpleAmbientOrders : Finset ℕ := insert 7200 properSimpleAmbientOrders

/-- Removing all proper socles from any subset of the twenty-seven orders leaves only simple groups. -/
theorem radical_free_sum_le_simple_add_of_all_subsets (R : Finset ℕ) (hR : R ⊆ simpleAmbientOrders) :
    ∑ n ∈ R, gWith (fun G => solvableRadical G = ⊥) n ≤
      (∑ n ∈ R, gWith (fun G => IsSimpleGroup G) n) + 74055771878571078445279859 := by
  have hsub : R.erase 7200 ⊆ properSimpleAmbientOrders := by
    intro n hn
    obtain ⟨hne, hm⟩ := mem_erase.mp hn
    exact (mem_insert.mp (hR hm)).resolve_left hne
  have hh := radical_free_sum_le_simple_add_of_subset _ hsub
  by_cases hmem : 7200 ∈ R
  · have ha := Finset.sum_erase_add R (fun n => gWith (fun G => solvableRadical G = ⊥) n) hmem
    have hb := Finset.sum_erase_add R (fun n => gWith (fun G => IsSimpleGroup G) n) hmem
    have hc := radical_free_order7200_le_simple_add
    omega
  · rw [Finset.erase_eq_of_notMem hmem] at hh
    omega

end Erdos1160.SeedThirteen
