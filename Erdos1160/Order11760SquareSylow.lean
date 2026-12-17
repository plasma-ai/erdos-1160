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
    (hd : Nat.card H ∣ 11760) (hlt : Nat.card H < 11760) (hp : 49 ∣ Nat.card H)
    (hq : 5 ∣ Nat.card H) (hf : 11760 ∣ (11760 / Nat.card H).factorial)
    (Q : Sylow 7 H) (hQ : Nat.card Q = 49) : Q.toSubgroup.Normal := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have ht : ∀ d ∈ socleFactoredDivisors 11760, d < 11760 → 49 ∣ d → 5 ∣ d →
      (11760 / d ≤ 32 → 11760 ∣ (11760 / d).factorial) → d = 735 ∨ d ∈ ({245, 490} : Finset ℕ) := by decide +kernel
  rcases ht _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) hlt hp hq (fun _ => hf) with h | h
  · exact normal_sylow_of_least_complement (k := 5) (m := 245) Q hQ h
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have htest : ∀ d ∈ ({245, 490} : Finset ℕ), ∀ r ∈ socleFactoredDivisors (d / 49),
        r ≡ 1 [MOD 7] → r = 1 := by decide +kernel
    have hi := Q.card_dvd_index
    rw [index_eq_card_div, hQ] at hi
    have hpos : ∀ d ∈ ({245, 490} : Finset ℕ), d / 49 ≠ 0 := by decide +kernel
    exact normal_sylow_of_unique_count Q (htest _ h _ (socleFactoredDivisors_eq _ ▸
      Nat.mem_divisors.mpr ⟨hi, hpos _ h⟩) (card_sylow_modEq_one 7 H))

private theorem exists_order11760_faithful_action (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 11760) : ∃ f : G →* Perm (Fin 30), Function.Injective f := by
  obtain ⟨H, hH, _, hsmall, _⟩ := exists_small_index_and_sylow_count_of_shared_sylow_test
    (p := 7) (a := 2) (m := 240) (u := 49) (v := 7) (by decide +kernel) hG (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  exact exists_embedding_perm_of_le (by omega : H.index ≤ 30) (exists_embedding_of_simple_subgroup_index H hH rfl)

theorem gWith_order11760_simple_le : gWith (fun G => IsSimpleGroup G) 11760 ≤ 169931421984861205425621461875824 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hS (S : Sylow 7 (Perm (Fin 30))) : Nat.card S = 2401 := by
    have hh : Nat.card (Perm (Fin 30)) = 7 ^ 4 * 110475993257888820756480000000 := by rw [Nat.card_perm, Nat.card_fin]; decide +kernel
    exact (sylow_card_index_of_card_eq_prime_pow_mul S hh (by decide +kernel)).1
  have hm (S : Sylow 7 (Perm (Fin 30))) : Nat.card {T : Subgroup S // Nat.card T = 49} ≤ 5764801 := by
    apply (card_subgroups_of_order_le_sylow_product_shortened S 49).trans
    rw [hS]
    decide +kernel
  have hq : Nat.card {x : Perm (Fin 30) // orderOf x = 5} ≤ 29477413354747406792640624 := by
    have h := card_prime_order_permutations_le_type_sum (d := 30) (by decide : Nat.Prime 5)
    simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  apply (gWith_le_prime_power_marks_one_generator_of_exists (A := Perm (Fin 30)) (p := 7) (q := 5)
    (u := 49) (fun G => IsSimpleGroup G) (by decide +kernel) hm ?_ ?_).trans
  · exact (Nat.mul_le_mul_left _ hq).trans_eq (by decide +kernel)
  · intro G hG hi P
    let : IsSimpleGroup G := hi
    exact exists_square_sylow_mover (m := 240) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) local_sylow_normal G hG P
  · intro G hG hi
    exact @exists_order11760_faithful_action G hi hG

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.gWith_order11760_simple_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.gWith_order11760_simple_le
