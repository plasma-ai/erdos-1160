module

public import Erdos1160.OddPrimeSubgroupCount
public import Erdos1160.PrimeOrderPermutationInventory
public import Erdos1160.PrimePowerOneGeneratorCount
public import Erdos1160.PrimeSquareDegree

/-!
# Simple groups with small permutation representations

Mark a Sylow subgroup inside a fixed Sylow subgroup of the symmetric
group. The possible marks are counted by their index. If every proper
subgroup containing the mark has index over it less than `p²`, two
elements of order `p` complete a generating set. At order 20412 one involution suffices.
-/

@[expose] public section

open Subgroup Equiv Erdos1160.SeedThirteen

namespace Erdos1160

private theorem simple_le_of_odd_sylow_mark {n d p a m k t : ℕ}
    (hfaith : ∀ G : FiniteGrp.{0}, IsSimpleGroup G → Nat.card G = n →
      ∃ f : G →* Perm (Fin d), Function.Injective f)
    (hp : p.Prime) (hodd : 3 ≤ p)
    (hn : n = p ^ a * m) (hm : ¬ p ∣ m) (hpn : p ∣ n)
    (hfact : d.factorial = p ^ a * p ^ k * t) (ht : ¬ p ∣ t)
    (hdiv : ∀ i ∈ socleFactoredDivisors n, p ^ a ∣ i → i < n →
      (n / i ≤ 32 → n ∣ (n / i).factorial) → i < p ^ a * p * p) :
    gWith (fun G => IsSimpleGroup G) n ≤
      2 * (p ^ k) ^ a * Nat.card {z : Perm (Fin d) // orderOf z = p} ^ 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let A := Perm (Fin d)
  let V : Sylow p A := default
  have hV : Nat.card V = p ^ a * p ^ k := by
    have hA : Nat.card A = p ^ (a + k) * t := by
      rw [Nat.card_perm, Nat.card_fin, pow_add, hfact]
    rw [← pow_add]
    exact (sylow_card_index_of_card_eq_prime_pow_mul V hA ht).1
  let B := {T : Subgroup V // Nat.card T = p ^ a}
  let M (b : B) : Subgroup A := b.val.map V.toSubgroup.subtype
  rw [socleFactoredDivisors_eq] at hdiv
  apply (gWith_simple_le_subgroup_marks_two_generators_of_mark_dvd hp hpn M hdiv ?_).trans
    (Nat.mul_le_mul_right _ (card_subgroups_odd_prime_power_le hp hodd V hV))
  intro G hi hG
  obtain ⟨f, hf⟩ := hfaith G hi hG
  let P : Sylow p G := default
  have hP := (sylow_card_index_of_card_eq_prime_pow_mul P (hG.trans hn) hm).1
  obtain ⟨U, hU⟩ := (P.isPGroup'.map f).exists_le_sylow
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq A U V
  let j := (MulAut.conj x).toMonoidHom.comp f
  have hj : Function.Injective j := (MulAut.conj x).injective.comp hf
  let W := P.toSubgroup.map j
  have hWV : W ≤ V.toSubgroup := by
    rw [← hx]
    change P.toSubgroup.map ((MulAut.conj x).toMonoidHom.comp f) ≤
      U.toSubgroup.map (MulAut.conj x).toMonoidHom
    rw [← Subgroup.map_map]
    exact Subgroup.map_mono hU
  let T := W.subgroupOf V.toSubgroup
  have hT : Nat.card T = p ^ a := (Nat.card_congr (subgroupOfEquivOfLe hWV).toEquiv).trans
    ((card_map_of_injective hj).trans hP)
  exact ⟨P.toSubgroup, hP, j, hj, ⟨T, hT⟩, (map_subgroupOf_eq_of_le hWV).symm⟩

namespace SeedFifteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem simple_18468_le : gWith (fun G => IsSimpleGroup G) 18468 ≤ 2 ^ 144 := by
  have hp : Nat.Prime 19 := by decide
  have h := card_prime_order_permutations_le_type_sum (d := 19) hp
  simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
  apply (simple_le_of_odd_sylow_mark (d := 19) (a := 1) (k := 0) (m := 972)
    (t := Nat.factorial 19 / 19 ^ 1) ?_ hp (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)).trans (by decide +kernel)
  · intro G hi hG
    let : IsSimpleGroup G := hi
    exact exists_embedding_of_sylow_degree_test (by decide : Nat.Prime 3) hG (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem simple_18816_le : gWith (fun G => IsSimpleGroup G) 18816 ≤ 2 ^ 144 := by
  have hp : Nat.Prime 7 := by decide
  have h := card_prime_order_permutations_le_type_sum (d := 16) hp
  simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
  apply (simple_le_of_odd_sylow_mark (d := 16) (a := 2) (k := 0) (m := 384)
    (t := Nat.factorial 16 / 7 ^ 2) ?_ hp (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)).trans (by decide +kernel)
  · intro G hi hG
    let : IsSimpleGroup G := hi
    exact exists_embedding_of_prime_square_degree_test hp hG (m := 384) (by decide)
      (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem simple_19440_le : gWith (fun G => IsSimpleGroup G) 19440 ≤ 2 ^ 144 := by
  have hp : Nat.Prime 3 := by decide
  have h := card_prime_order_permutations_le_type_sum (d := 20) hp
  simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
  apply (simple_le_of_odd_sylow_mark (d := 20) (a := 5) (k := 3) (m := 80)
    (t := Nat.factorial 20 / 3 ^ 8) ?_ hp (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)).trans (by decide +kernel)
  · intro G hi hG
    let : IsSimpleGroup G := hi
    exact exists_embedding_of_sylow_degree_test (by decide : Nat.Prime 3) hG (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem simple_21384_le : gWith (fun G => IsSimpleGroup G) 21384 ≤ 2 ^ 144 := by
  have hp : Nat.Prime 3 := by decide
  have h := card_prime_order_permutations_le_type_sum (d := 22) hp
  simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
  apply (simple_le_of_odd_sylow_mark (d := 22) (a := 5) (k := 4) (m := 88)
    (t := Nat.factorial 22 / 3 ^ 9) ?_ hp (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)).trans (by decide +kernel)
  · intro G hi hG
    let : IsSimpleGroup G := hi
    exact exists_embedding_of_sylow_degree_test (by decide : Nat.Prime 3) hG (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem simple_24000_le : gWith (fun G => IsSimpleGroup G) 24000 ≤ 2 ^ 144 := by
  have hp : Nat.Prime 5 := by decide
  have h := card_prime_order_permutations_le_type_sum (d := 16) hp
  simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
  apply (simple_le_of_odd_sylow_mark (d := 16) (a := 3) (k := 0) (m := 192)
    (t := Nat.factorial 16 / 5 ^ 3) ?_ hp (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)).trans (by decide +kernel)
  · intro G hi hG
    let : IsSimpleGroup G := hi
    exact exists_embedding_of_sylow_degree_test (by decide : Nat.Prime 5) hG (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem simple_27000_le : gWith (fun G => IsSimpleGroup G) 27000 ≤ 2 ^ 144 := by
  have hp : Nat.Prime 5 := by decide
  have h := card_prime_order_permutations_le_type_sum (d := 18) hp
  simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
  apply (simple_le_of_odd_sylow_mark (d := 18) (a := 3) (k := 0) (m := 216)
    (t := Nat.factorial 18 / 5 ^ 3) ?_ hp (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)).trans
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)).trans (by decide +kernel)
  · intro G hi hG
    let : IsSimpleGroup G := hi
    exact exists_embedding_of_sylow_degree_test (by decide : Nat.Prime 5) hG (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem simple_20412_le : gWith (fun G => IsSimpleGroup G) 20412 ≤ 2 ^ 144 := by
  let A := Perm (Fin 28)
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hA : Nat.card A = 3 ^ 13 * (Nat.factorial 28 / 3 ^ 13) := by
    rw [Nat.card_perm, Nat.card_fin]
    decide +kernel
  have hV (V : Sylow 3 A) : Nat.card V = 3 ^ 6 * 3 ^ 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul V hA (by decide +kernel)).1
  have h := card_prime_order_permutations_le_type_sum (d := 28) Nat.prime_two
  simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
  apply (gWith_le_prime_power_marks_one_generator (A := A) (u := 3 ^ 6)
    (fun G => IsSimpleGroup G) Nat.prime_three Nat.prime_two (by decide)
    (fun V => card_subgroups_odd_prime_power_le Nat.prime_three le_rfl V (hV V)) ?_ ?_).trans
  · exact (Nat.mul_le_mul_left _ h).trans (by decide +kernel)
  · intro G hG hi P
    let : IsSimpleGroup G := hi
    have hP := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 6) (k := 28) hG (by decide)).1
    refine ⟨hP, fun x hx => ?_⟩
    let H := P.toSubgroup ⊔ zpowers x
    change H = ⊤
    by_contra ht
    have hc := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
      (fun he => ht (top_le_iff.mp (he ▸ H.normalCore_le)))
    have hf := card_core_quotient_dvd_factorial H
    rw [← index_eq_card, hc, index_bot, hG, H.index_eq_card_div, hG] at hf
    have hd : Nat.card H ∈ socleFactoredDivisors 20412 := by
      rw [socleFactoredDivisors_eq]
      exact Nat.mem_divisors.mpr ⟨hG ▸ H.card_subgroup_dvd_card, by decide⟩
    have test : ∀ i ∈ socleFactoredDivisors 20412, 3 ^ 6 ∣ i → 2 ∣ i → i < 20412 →
        ¬ 20412 ∣ (20412 / i).factorial := by decide +kernel
    exact test _ hd (hP ▸ card_dvd_of_le (show P.toSubgroup ≤ H from le_sup_left))
      (hx ▸ H.orderOf_dvd_natCard ((show zpowers x ≤ H from le_sup_right) (mem_zpowers x)))
      ((card_lt_of_lt (lt_top_iff_ne_top.mpr ht)).trans_eq (card_top.trans hG)) hf
  · intro G hG hi
    let : IsSimpleGroup G := hi
    exact exists_embedding_of_sylow_degree_test Nat.prime_three hG (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem simple_19600_eq_zero : gWith (fun G => IsSimpleGroup G) 19600 = 0 :=
  simple_zero_of_prime_square_degree_test (p := 5) (m := 784) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem simple_21168_eq_zero : gWith (fun G => IsSimpleGroup G) 21168 = 0 :=
  simple_zero_of_prime_square_degree_test (p := 7) (m := 432) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem simple_22400_eq_zero : gWith (fun G => IsSimpleGroup G) 22400 = 0 :=
  simple_zero_of_prime_square_degree_test (p := 5) (m := 896) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem simple_26460_eq_zero : gWith (fun G => IsSimpleGroup G) 26460 = 0 :=
  simple_zero_of_prime_square_degree_test (p := 7) (m := 540) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem simple_30576_eq_zero : gWith (fun G => IsSimpleGroup G) 30576 = 0 :=
  simple_zero_of_prime_square_degree_test (p := 7) (m := 624) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem simple_31752_eq_zero : gWith (fun G => IsSimpleGroup G) 31752 = 0 :=
  simple_zero_of_prime_square_degree_test (p := 7) (m := 648) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

end SeedFifteen

end Erdos1160
