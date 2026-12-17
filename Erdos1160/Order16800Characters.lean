module

public import Erdos1160.JointMoments
public import Erdos1160.Order16800Seven
public import Erdos1160.PairedInvolutions

/-!
# Two involution classes rule out simple groups of order 16800

The character degrees compatible with the class inverting a Sylow
seven-subgroup are incompatible with an involution in the center
of a Sylow two-subgroup.
-/

@[expose] public section

open Subgroup Erdos1160.CharacterRows Erdos1160.Order16800

namespace Erdos1160.SeedFifteen

set_option maxRecDepth 12288
set_option maxHeartbeats 15000000

private theorem joint_check :
    jointSearch 16800 7 6 32 (degreePairs (degreeTable 16800) 7 6) 6 0 6 (-1) [] = false := by
  decide +kernel

theorem simple_16800_eq_zero : gWith (fun G => IsSimpleGroup G) 16800 = 0 := by
  classical
  apply simple_count_zero_of_false (by decide) (by decide)
  intro G _ _ _ hG hns
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let T : Sylow 2 G := default
  have hT : Nat.card T = 32 :=
    (sylow_card_index_of_card_eq_prime_pow_mul T (a := 5) (k := 525) hG (by decide)).1
  obtain ⟨t, ht, hle⟩ := exists_central_involution T (by rw [hT]; decide)
  have hc : 32 ∣ Nat.card (centralizer ({t} : Set G)) := hT ▸ card_dvd_of_le hle
  have h := joint_test (p := 7) (t := 6) hG hns (by decide) (by decide) (by decide) rfl
    (seven_normalizer hG hns) t ht hc
  exact Bool.false_ne_true (joint_check.symm.trans h)

end Erdos1160.SeedFifteen
