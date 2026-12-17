module

public import Erdos1160.PointwiseNine
import Erdos1160.CumulativeTen
import Erdos1160.JointFiniteSeedAfter1512

/-! # The pointwise comparison through exponent eleven -/

@[expose] public section

open Finset

namespace Erdos1160

/-- The cumulative counts at ten and eleven extend the verified pointwise prefix. -/
theorem pointwise_le_eleven {n m : ℕ} (hn : 0 < n) (hnm : n ≤ 2 ^ m)
    (hm : m ≤ 11) : g n ≤ g (2 ^ m) := by
  by_cases h₉ : m ≤ 9
  · exact pointwise_le_nine hn hnm h₉
  rcases hnm.lt_or_eq with hlt | rfl
  · have hmem : n ∈ Ico 1 (2 ^ m) := mem_Ico.mpr ⟨hn, hlt⟩
    have hsingle := single_le_sum (f := g) (fun _ _ => Nat.zero_le _) hmem
    have hstrict : ∑ i ∈ Ico 1 (2 ^ m), g i < g (2 ^ m) := by
      have he : m = 10 ∨ m = 11 := by omega
      rcases he with rfl | rfl
      · exact cumulative_ten_lt_proved
      · exact cumulative_eleven_lt_proved
    exact (hsingle.trans_lt hstrict).le
  · exact le_rfl

end Erdos1160
