module

public import Erdos1160.DegreeThreeAction
public import Erdos1160.MultipleMoments
public import Erdos1160.SmallDegreeExclusions

/-!
# Exclusion of simple groups of order 27216

The Sylow three-subgroups have order 243 and index 112. Thus degree
three is impossible. The two exceptional characters at seven and the
remaining degrees cannot satisfy the class product equations.
-/

@[expose] public section

open Finset Erdos1160.CharacterRows

namespace Erdos1160.SeedFifteen

set_option maxHeartbeats 9000000
set_option maxRecDepth 8192

private theorem seven_27216 : ForcedInverter 27216 7 3888 3 0 0 := by decide +kernel

private theorem moments_27216 :
    multipleMoments 27216 7 3 2 (fun _ => true) ((degreeTable 27216).erase 3) = false := by
  decide +kernel

theorem simple_27216_eq_zero : gWith (fun G => IsSimpleGroup G) 27216 = 0 := by
  classical
  apply simple_count_zero_of_false (by decide) (by decide)
  intro G _ _ _ hG hns
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let P : Sylow 3 G := default
  obtain ⟨hP, hi⟩ :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 5) (k := 112) hG (by decide)
  have hd (z : Irr G) (hz : z ≠ Irr.one) : z.degreeNat ∈ (degreeTable 27216).erase 3 := by
    refine mem_erase.mpr ⟨?_, degree_mem hG (by decide) hns z hz⟩
    exact no_degree_three_of_sylow hns P (by rw [hi, hP]; decide) z hz
  have rows := moment_rows hG hns (by decide) (by decide) (by decide) rfl (by decide)
    seven_27216
  have h := rows.multiple (k := 2) (by decide) rfl (by decide) (degree_sum hG) degree_one hd
  exact Bool.false_ne_true (moments_27216.symm.trans h)

end Erdos1160.SeedFifteen
