module

public import Erdos1160.Order6048Generation
public import Erdos1160.PrimePowerOneGeneratorCount
public import Erdos1160.IndexFiveMarkedSimpleCounts

@[expose] public section

open Subgroup Equiv Finset

namespace Erdos1160.SeedThirteen

def Order6048SmallAction (G : FiniteGrp.{0}) : Prop :=
  IsSimpleGroup G ∧ ∃ f : G →* Perm (Fin 16), Function.Injective f

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem gWith_order6048_small_action_le : gWith Order6048SmallAction 6048 ≤ 188080502658048000 := by
  have h6 (S : Sylow 3 (Perm (Fin 16))) : Nat.card S = 3 ^ 6 := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hh : Nat.card (Perm (Fin 16)) = 3 ^ 6 * 28700672000 := by rw [Nat.card_perm, Nat.card_fin]; decide +kernel
    exact (sylow_card_index_of_card_eq_prime_pow_mul S hh (by decide +kernel)).1
  have h3 (T : Type) [Group T] [Finite T] (hT : Nat.card T = 3 ^ 3) :
      Nat.card {U : Subgroup T // Nat.card U = 3 ^ 3} ≤ 1 := card_subgroups_full_order_le_one T hT
  have h4 := card_subgroups_prime_power_step_le (a := 3) Nat.prime_three (by decide : 3 ≤ 3) (by decide +kernel) h3
  have h5 := card_subgroups_prime_power_step_le (a := 4) Nat.prime_three (by decide : 3 ≤ 4) (by decide +kernel) h4
  have hm := card_subgroups_prime_power_step_le (a := 5) Nat.prime_three (by decide : 3 ≤ 5) (by decide +kernel) h5
  have hx : Nat.card {z : Perm (Fin 16) // orderOf z = 7} ≤ 106757164800 := by
    have h := card_prime_order_permutations_le_type_sum (d := 16) Nat.prime_seven
    simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  apply (gWith_le_prime_power_marks_one_generator (A := Perm (Fin 16)) (p := 3) (q := 7) (u := 27)
    (B := 364 * (121 * 40)) Order6048SmallAction Nat.prime_three Nat.prime_seven (by decide)
    (fun S => hm _ (h6 S)) ?_ (fun _ _ h => h.2)).trans
  · exact (Nat.mul_le_mul_left _ hx).trans_eq (by decide)
  · intro G hG hF P
    let : IsSimpleGroup G := hF.1
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact ⟨(sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 224) hG (by decide)).1,
      order6048_sylow_three_join_seven_eq_top G hG P⟩

end Erdos1160.SeedThirteen
