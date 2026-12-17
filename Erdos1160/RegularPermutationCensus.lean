module

public import Erdos1160.GeneratorTupleQuotientCover
import all Erdos1160.FullIndexPrimeSylowCount
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Small group counts from regular permutation actions -/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- The regular permutation action and the prime-factor length bound determine the class. -/
theorem g_le_regular_permutation_tuples_primeFactorsLength (n : ℕ) :
    g n ≤ n.factorial ^ n.primeFactorsList.length := by
  let P (G : FiniteGrp.{0}) := (∃ f : G →* Equiv.Perm (Fin n), Function.Injective f) ∧
    Group.rank G ≤ n.primeFactorsList.length
  have hcover : g n ≤ gWith P n := by
    rw [g, gWith]
    refine Set.ncard_le_ncard (Set.image_mono ?_) (classesWith_finite P n)
    intro G hG
    change Nat.card G = n at hG
    let e : G ≃ Fin n := (Finite.equivFin G).trans (finCongr hG)
    let f := MulAction.toPermHom G G
    have hf : Function.Injective f := by
      intro x y h
      have he := congrArg (fun g : Equiv.Perm G => g 1) h
      change x * 1 = y * 1 at he
      simpa only [mul_one] using he
    have hr := rank_le_prime_factor_length G
    rw [hG] at hr
    exact ⟨hG, ⟨e.permCongrHom.toMonoidHom.comp f, e.permCongrHom.injective.comp hf⟩, hr⟩
  exact hcover.trans (gWith_of_embeds_perm_rank_le n n n.primeFactorsList.length)

/-- Prime factors counted with multiplicity fit between successive powers of two. -/
theorem primeFactorsList_length_le_log2 (n : ℕ) : n.primeFactorsList.length ≤ n.log2 := by
  by_cases hn : n = 0
  · subst n
    rw [Nat.primeFactorsList_zero, List.length_nil]
    exact Nat.zero_le _
  · exact (Nat.le_log2 hn).mpr ((List.pow_length_le_prod n.primeFactorsList 2
      (fun _ hp => (Nat.prime_of_mem_primeFactorsList hp).two_le)).trans_eq (Nat.prod_primeFactorsList hn))

/-- The regular permutation action and at most `log₂ n` generators determine the class. -/
theorem g_le_regular_permutation_tuples (n : ℕ) : g n ≤ n.factorial ^ n.log2 :=
  (g_le_regular_permutation_tuples_primeFactorsLength n).trans
    (Nat.pow_le_pow_right (Nat.factorial_pos n) (primeFactorsList_length_le_log2 n))

private theorem factorial_pow_le_binary_cubic_of_budget {n k s : ℕ}
    (h : Nat.clog 2 n * n * k ≤ s ^ 3 + 2 * s) : n.factorial ^ k ≤ 2 ^ (s ^ 3 + 2 * s) := by
  calc
    _ ≤ (n ^ n) ^ k := Nat.pow_le_pow_left (Nat.factorial_le_pow n) _
    _ ≤ ((2 ^ Nat.clog 2 n) ^ n) ^ k := by
      exact Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) _) _
    _ ≤ _ := by
      rw [← pow_mul, ← pow_mul, ← Nat.mul_assoc]
      exact Nat.pow_le_pow_right Nat.two_pos h

/-- The prime-factor length gives the regular-action tuple budget at each order. -/
theorem g_le_binary_cubic_of_prime_factor_tuple_budget {n s : ℕ}
    (h : Nat.clog 2 n * n * n.primeFactorsList.length ≤ s ^ 3 + 2 * s) : g n ≤ 2 ^ (s ^ 3 + 2 * s) :=
  (g_le_regular_permutation_tuples_primeFactorsLength n).trans (factorial_pow_le_binary_cubic_of_budget h)

/-- The regular-action count fits the cubic census whenever its tuple budget does. -/
theorem g_le_binary_cubic_of_permutation_budget {n s : ℕ}
    (h : Nat.clog 2 n * n * n.log2 ≤ s ^ 3 + 2 * s) : g n ≤ 2 ^ (s ^ 3 + 2 * s) :=
  (g_le_regular_permutation_tuples n).trans (factorial_pow_le_binary_cubic_of_budget h)

private theorem four_clog_square_le (s : ℕ) (hs : 1024 ≤ s) :
    4 * (Nat.clog 2 s) ^ 2 ≤ s := by
  let k := Nat.clog 2 s
  have hk : 10 ≤ k := by
    have ht : 2 ^ 9 < s := by omega
    exact (Nat.lt_clog_iff_pow_lt (by decide)).2 ht
  have hb : 2 ^ (k - 1) < s :=
    (Nat.lt_clog_iff_pow_lt (by decide)).1 (show k - 1 < k by omega)
  have hstep (j : ℕ) : 4 * (10 + j) ^ 2 ≤ 2 ^ (9 + j) := by
    induction j with
    | zero => decide
    | succ j ih =>
      have hi : 4 * (10 + j + 1) ^ 2 ≤ 2 * (4 * (10 + j) ^ 2) := by
        nlinarith only [Nat.zero_le j, Nat.zero_le (j * j)]
      change 4 * (10 + j + 1) ^ 2 ≤ 2 ^ (9 + j + 1)
      exact (hi.trans (Nat.mul_le_mul_left 2 ih)).trans_eq (pow_succ' 2 (9 + j)).symm
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
  have hsub : k - 1 = 9 + j := by omega
  change 4 * k ^ 2 ≤ s
  exact ((hj ▸ hstep j : 4 * k ^ 2 ≤ 2 ^ (9 + j)).trans (by rw [← hsub]; exact hb.le))

/-- Orders at most the square of the available log scale fit the binary cubic budget. -/
theorem g_le_binary_cubic_of_small_order {n s : ℕ} (hn : 0 < n) (hs : 1024 ≤ s)
    (hns : n ≤ s ^ 2) : g n ≤ 2 ^ (s ^ 3 + 2 * s) := by
  let k := Nat.clog 2 s
  have hclog : Nat.clog 2 n ≤ 2 * k := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm 2 k, pow_mul]
    exact hns.trans (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) s) 2)
  have hlog : n.log2 ≤ 2 * k :=
    ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.log2_self_le hn.ne').trans (Nat.le_pow_clog (by decide) n))).trans hclog
  apply g_le_binary_cubic_of_permutation_budget
  calc
    _ ≤ (2 * k) * s ^ 2 * (2 * k) := Nat.mul_le_mul (Nat.mul_le_mul hclog hns) hlog
    _ = (4 * k ^ 2) * s ^ 2 := by ring
    _ ≤ s * s ^ 2 := Nat.mul_le_mul_right _ (four_clog_square_le s hs)
    _ ≤ s ^ 3 + 2 * s := by rw [pow_succ' s 2]; exact Nat.le_add_right _ _

end Erdos1160

/-- info: 'Erdos1160.g_le_binary_cubic_of_small_order' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_le_binary_cubic_of_small_order

/-- info: 'Erdos1160.g_le_binary_cubic_of_permutation_budget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_le_binary_cubic_of_permutation_budget

/-- info: 'Erdos1160.g_le_binary_cubic_of_prime_factor_tuple_budget' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_le_binary_cubic_of_prime_factor_tuple_budget
