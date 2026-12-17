module

public import Erdos1160.WeightedCosetWords

@[expose] public section

namespace Erdos1160.WeightedCosets

theorem cost_le_table (width table : ℕ → ℕ) (n : ℕ) (hz : 1 ≤ table 0)
    (hs : ∀ k : Fin n, (∑ j : Fin (k.val+1), width j * table (k.val-j.val)) ≤ table (k.val+1)) :
    cost width n ≤ table n := by
  have hh (t : ℕ) (ht : t ≤ n) : cost width t ≤ table t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      cases t with
      | zero => rw [cost]; exact hz
      | succ t =>
        rw [cost]
        exact (Finset.sum_le_sum (fun (j : Fin (t+1)) _ => Nat.mul_le_mul_left (width j) (ih (t-j.val) (by omega) (by omega)))).trans
          (hs ⟨t,by omega⟩)
  exact hh n le_rfl

end Erdos1160.WeightedCosets
