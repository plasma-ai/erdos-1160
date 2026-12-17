module

public import Erdos1160.InverterCases
public import Erdos1160.MultipleMoments
public import Erdos1160.SmallDegreeExclusions

/-!
# Orders excluded by the involution class product formula

For each of these orders the equations at one self-centralizing Sylow
subgroup have no solution. All exceptional characters have the same
trace at the involution inverting a Sylow generator.
-/

@[expose] public section

open Erdos1160.CharacterRows

namespace Erdos1160.SeedFifteen

private theorem multiple_zero {n p a t k d e : ℕ}
    (hp : p.Prime) (hp' : 2 < p) (hn : 2 < n) (h₂ : 2 ∣ n) (he : n = p * a)
    (hna : ¬ p ∣ a) (htest : ForcedInverter n p a t d e)
    (ht : 0 < t) (hk : k * t = p - 1) (hk' : 0 < k)
    (hcheck : multipleMoments n p t k = false) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  classical
  apply simple_count_zero_of_false hn h₂
  intro G _ _ _ hG hns
  let : Fact p.Prime := ⟨hp⟩
  have rows := moment_rows hG hns hp' hn h₂ he hna htest
  have h := rows.multiple ht hk hk' (degree_sum hG) degree_one (degree_mem hG h₂ hns)
  exact Bool.false_ne_true (hcheck.symm.trans h)

set_option maxHeartbeats 14000000
set_option maxRecDepth 16384

theorem simple_19656_eq_zero : gWith (fun G => IsSimpleGroup G) 19656 = 0 := by
  exact multiple_zero (k := 3) (by decide) (by decide) (by decide) (by decide) rfl (by decide)
    thirteen_19656 (by decide) rfl (by decide) (by decide +kernel)

theorem simple_23400_eq_zero : gWith (fun G => IsSimpleGroup G) 23400 = 0 := by
  exact multiple_zero (k := 2) (by decide) (by decide) (by decide) (by decide) rfl (by decide)
    thirteen_23400 (by decide) rfl (by decide) (by decide +kernel)

theorem simple_23940_eq_zero : gWith (fun G => IsSimpleGroup G) 23940 = 0 := by
  exact multiple_zero (k := 3) (by decide) (by decide) (by decide) (by decide) rfl (by decide)
    nineteen_23940 (by decide) rfl (by decide) (by decide +kernel)

end Erdos1160.SeedFifteen
