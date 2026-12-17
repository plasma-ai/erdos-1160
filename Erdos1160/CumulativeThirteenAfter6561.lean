module

public import Erdos1160.CumulativeThirteenAfterTransfer
public import Erdos1160.Order6561Count

public section

open Finset

namespace Erdos1160.SeedThirteen

@[expose] def after6561SolvableOrders := remainingSolvableOrders \ {6561}

private theorem charge_6561 (s : Finset ℕ) (f : ℕ → ℕ) (b : ℕ)
    (hf : f 6561 ≤ 1833032861906530276660035780)
    (h : (∑ n ∈ s \ {6561}, f n) + b ≤ 5728810730542663950281765112) :
    (∑ n ∈ s, f n) + b ≤ 7561843592449194226941800892 := by
  rw [sdiff_singleton_eq_erase] at h
  by_cases hn : 6561 ∈ s
  · have he := sum_erase_add s f hn
    omega
  · rw [erase_eq_of_notMem hn] at h
    omega

private theorem charge_solvable (s t : Finset ℕ)
    (h : (∑ n ∈ s \ {6561}, gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ t, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      5728810730542663950281765112) :
    (∑ n ∈ s, gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ t, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      7561843592449194226941800892 := by
  have hb : gWith (fun G => Group.IsSolvable G) 6561 ≤ g 6561 :=
    Set.ncard_le_ncard (Set.image_mono (fun _ he => he.1)) (classes_finite _)
  exact charge_6561 s (fun n => gWith (fun G => Group.IsSolvable G) n)
    (∑ n ∈ t, gWith (fun G => ¬ Group.IsSolvable G) n)
    (hb.trans Order6561.order6561_count_le) h

/-- Eight solvable orders remain after charging the groups of order 6561. -/
theorem finiteCumulative_fourteen_of_after6561
    (h : (∑ n ∈ (remainingSolvableOrders \ {6561}), gWith (fun G => Group.IsSolvable G) n) +
      (∑ n ∈ remainingNonsolvableOrders, gWith (fun G => ¬ Group.IsSolvable G) n) ≤
      5728810730542663950281765112) : FiniteCumulative 14 := by

  exact finiteCumulative_fourteen_of_after_transfer
    (charge_solvable remainingSolvableOrders remainingNonsolvableOrders h)

end Erdos1160.SeedThirteen
