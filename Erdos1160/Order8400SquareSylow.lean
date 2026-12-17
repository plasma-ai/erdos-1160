module

public import Erdos1160.SquareSylowOneMover
import Erdos1160.IndexPrimeTwoGeneratorCount
public import Erdos1160.PrimeOrderPermutationInventory
import all Erdos1160.SquareSylowOneMover

@[expose] public section

open Finset Subgroup Equiv Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem local_sylow_normal (H : Type) [Group H] [Finite H]
    (hd : Nat.card H ∣ 8400) (hlt : Nat.card H < 8400) (hp : 25 ∣ Nat.card H)
    (hq : 7 ∣ Nat.card H) (hf : 8400 ∣ (8400 / Nat.card H).factorial)
    (Q : Sylow 5 H) (hQ : Nat.card Q = 25) : Q.toSubgroup.Normal := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have ht : ∀ d ∈ socleFactoredDivisors 8400, d < 8400 → 25 ∣ d → 7 ∣ d →
      (8400 / d ≤ 32 → 8400 ∣ (8400 / d).factorial) → d = 525 ∨ d ∈ ({175, 350, 700} : Finset ℕ) := by decide +kernel
  rcases ht _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) hlt hp hq (fun _ => hf) with h | h
  · exact normal_sylow_of_least_complement (k := 7) (m := 175) Q hQ h
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have htest : ∀ d ∈ ({175, 350, 700} : Finset ℕ), ∀ r ∈ socleFactoredDivisors (d / 25),
        r ≡ 1 [MOD 5] → r = 1 := by decide +kernel
    have hi := Q.card_dvd_index
    rw [index_eq_card_div, hQ] at hi
    have hpos : ∀ d ∈ ({175, 350, 700} : Finset ℕ), d / 25 ≠ 0 := by decide +kernel
    exact normal_sylow_of_unique_count Q (htest _ h _ (socleFactoredDivisors_eq _ ▸
      Nat.mem_divisors.mpr ⟨hi, hpos _ h⟩) (card_sylow_modEq_one 5 H))

private theorem exists_order8400_faithful_action (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 8400) : ∃ f : G →* Perm (Fin 28), Function.Injective f := by
  obtain ⟨v, hv, hf⟩ := exists_five_square_index (m := 336) hG (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (Icc 1 28) (by decide +kernel) (by decide +kernel)
  exact exists_embedding_perm_of_le (mem_Icc.mp hv).2 hf

theorem gWith_order8400_simple_le : gWith (fun G => IsSimpleGroup G) 8400 ≤ 1298923413753892741882031250000000 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hS (S : Sylow 5 (Perm (Fin 28))) : Nat.card S = 15625 := by
    have hh : Nat.card (Perm (Fin 28)) = 5 ^ 6 * 19512854055149687072096256 := by rw [Nat.card_perm, Nat.card_fin]; decide +kernel
    exact (sylow_card_index_of_card_eq_prime_pow_mul S hh (by decide +kernel)).1
  have hm (S : Sylow 5 (Perm (Fin 28))) : Nat.card {T : Subgroup S // Nat.card T = 25} ≤ 244140625 := by
    apply (card_subgroups_of_order_le_sylow_product_shortened S 25).trans
    rw [hS]
    decide +kernel
  have hq : Nat.card {x : Perm (Fin 28) // orderOf x = 7} ≤ 5320390302735944670748800 := by
    have h := card_prime_order_permutations_le_type_sum (d := 28) (by decide : Nat.Prime 7)
    simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  apply (gWith_le_prime_power_marks_one_generator_of_exists (A := Perm (Fin 28)) (p := 5) (q := 7)
    (u := 25) (fun G => IsSimpleGroup G) (by decide +kernel) hm ?_ ?_).trans
  · exact (Nat.mul_le_mul_left _ hq).trans_eq (by decide +kernel)
  · intro G hG hi P
    let : IsSimpleGroup G := hi
    exact exists_square_sylow_mover (m := 336) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) local_sylow_normal G hG P
  · intro G hG hi
    exact @exists_order8400_faithful_action G hi hG

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.gWith_order8400_simple_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.gWith_order8400_simple_le
