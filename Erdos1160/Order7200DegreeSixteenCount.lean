module

public import Erdos1160.IndexFiveMarkedSimpleCounts

public section

open Equiv Finset Subgroup

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem gWith_order7200_simple_le_of_embedding
    (hfaith : ∀ G : FiniteGrp.{0}, IsSimpleGroup G → Nat.card G = 7200 →
      ∃ f : G →* Perm (Fin 16), Function.Injective f) :
    gWith (fun G => IsSimpleGroup G) 7200 ≤ 25141503019537458118656 := by
  have hperm : Nat.card {z : Perm (Fin 16) // orderOf z = 5} ≤ 28478346624 := by
    have h := card_prime_order_permutations_le_type_sum (d := 16) Nat.prime_five
    simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  apply (gWith_simple_le_index_prime_sylow_two_generators_of_mark_dvd (A := Perm (Fin 16)) (p := 5) (q := 5)
    (u := 25) (a := 3) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) (by decide)
    ?_ ?_).trans
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hperm 2)).trans_eq (by decide)
  · intro G hG P
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    exact (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 288) hG (by decide)).1
  · intro P
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have hA : Nat.card (Perm (Fin 16)) = 5 ^ 3 * 167382319104 := by
      rw [Nat.card_perm, Nat.card_fin]
      decide +kernel
    exact (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) hA (by decide +kernel)).1
  · rw [← socleFactoredDivisors_eq]
    decide +kernel
  · exact hfaith

end Erdos1160.SeedThirteen

/-- info: 'Erdos1160.SeedThirteen.gWith_order7200_simple_le_of_embedding' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedThirteen.gWith_order7200_simple_le_of_embedding
