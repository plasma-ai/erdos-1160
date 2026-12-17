module

public import Erdos1160.IndexPrimeTwoGeneratorCount
public import Erdos1160.FiveSquareSharedIndex
public import Erdos1160.PrimeOrderPermutationInventory

@[expose] public section

open Finset Equiv Subgroup

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem gWith_order4800_simple_le : gWith (fun G => IsSimpleGroup G) 4800 ≤ 25141503019537458118656 := by
  have hperm : Nat.card {z : Perm (Fin 16) // orderOf z = 5} ≤ 28478346624 := by
    have h := card_prime_order_permutations_le_type_sum (d := 16) Nat.prime_five
    simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  apply (gWith_simple_le_index_prime_sylow_two_generators (A := Perm (Fin 16)) (p := 5) (q := 5)
    (u := 25) (a := 3) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) (by decide)
    ?_ ?_).trans
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hperm 2)).trans_eq (by decide)
  · intro G hG P
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    exact (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 192) hG (by decide)).1
  · intro P
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have hA : Nat.card (Perm (Fin 16)) = 5 ^ 3 * 167382319104 := by
      rw [Nat.card_perm, Nat.card_fin]
      decide +kernel
    exact (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) hA (by decide +kernel)).1
  · rw [← socleFactoredDivisors_eq]
    decide +kernel
  · intro G hi hG
    obtain ⟨k, hk, hh⟩ := @action_degrees_of_simple_order4800 G hi hG
    apply exists_embedding_perm_of_le (d := k) _ hh
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hk
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem gWith_order5400_simple_le : gWith (fun G => IsSimpleGroup G) 5400 ≤ 63031187037886616740294656 := by
  have hperm : Nat.card {z : Perm (Fin 18) // orderOf z = 5} ≤ 1425925698624 := by
    have h := card_prime_order_permutations_le_type_sum (d := 18) Nat.prime_five
    simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  apply (gWith_simple_le_index_prime_sylow_two_generators (A := Perm (Fin 18)) (p := 5) (q := 5)
    (u := 25) (a := 3) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) (by decide)
    ?_ ?_).trans
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hperm 2)).trans_eq (by decide)
  · intro G hG P
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    exact (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 216) hG (by decide)).1
  · intro P
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have hA : Nat.card (Perm (Fin 18)) = 5 ^ 3 * 51218989645824 := by
      rw [Nat.card_perm, Nat.card_fin]
      decide +kernel
    exact (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) hA (by decide +kernel)).1
  · rw [← socleFactoredDivisors_eq]
    decide +kernel
  · intro G hi hG
    obtain ⟨k, hk, hh⟩ := @action_degrees_of_simple_order5400 G hi hG
    apply exists_embedding_perm_of_le (d := k) _ hh
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hk
    omega

end Erdos1160.SeedThirteen
