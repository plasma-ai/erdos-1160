module

public import Erdos1160.ThreeOrbitProfileCounts
public import Erdos1160.OrderThreeHundredTwentyFourCubeOneBound
public import Erdos1160.Order5616Involutions
import Mathlib.Tactic.FinCases

/-! # The orbit-profile budget for a maximal stabilizer of order 324 -/

@[expose] public section

open Finset

namespace Erdos1160.Order12960

def profileWidth : Fin 6 → ℕ := ![4, 9, 12, 18, 27, 36]

private def cap (m : ℕ) : Fin 6 → ℕ := ![1, 4, 39, 13, 742, m]

private def base : ℕ → ℕ
  | 0 => 1
  | 4 => 1
  | 8 => 1
  | 9 => 4
  | 12 => 40
  | 13 => 8
  | 16 => 79
  | 17 => 12
  | 18 => 29
  | 20 => 118
  | 21 => 328
  | 22 => 74
  | 24 => 1678
  | 25 => 956
  | 26 => 135
  | 27 => 910
  | 28 => 4759
  | 29 => 1896
  | 30 => 3098
  | 31 => 2052
  | 32 => 9361
  | 33 => 21400
  | 34 => 10835
  | 35 => 3490
  | 36 => 81788
  | 37 => 77720
  | 38 => 25218
  | 39 => 85316
  | _ => 0

private def budget (m n : ℕ) := base n + if n = 36 then m else 0

private theorem numerical_steps (m : ℕ) (n : Fin 40) (hn : 0 < n.val) :
    (∑ i : Fin 6, cap m i * (if profileWidth i ≤ n.val then budget m (n.val - profileWidth i) else 0))
      ≤ budget m n.val := by
  have hlt : ∀ j : Fin 40, ∀ i : Fin 6, j.val - profileWidth i ≠ 36 := by
    intro j i
    have : 4 ≤ profileWidth i := by fin_cases i <;> decide
    omega
  let term (n k : ℕ) := if k ≤ n then base (n-k) else 0
  have hb : ∀ j : Fin 40, 0 < j.val →
      term j.val 4 + 4*term j.val 9 + 39*term j.val 12 + 13*term j.val 18 +
      742*term j.val 27 = base j.val := by decide +kernel
  have h36 : ∀ j : Fin 40, (if 36 ≤ j.val then base (j.val-36) else 0) =
      (if j.val = 36 then 1 else 0) := by
    intro j
    fin_cases j <;> decide +kernel
  simp only [budget, ite_eq_right (hlt n _), add_zero]
  rw [show (∑ i : Fin 6, cap m i * (if profileWidth i ≤ n.val then base (n.val-profileWidth i) else 0)) =
      (term n.val 4 + 4*term n.val 9 + 39*term n.val 12 + 13*term n.val 18 + 742*term n.val 27) +
        m * (if 36 ≤ n.val then base (n.val-36) else 0) by
    simp [Fin.sum_univ_succ, profileWidth, cap, term, Nat.add_assoc]; rfl]
  rw [hb n hn]
  rw [h36]
  split <;> simp

theorem orbit_profile_budget (T : Fin 6 → Type) [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)]
    (h4 : Nat.card (T 0) ≤ 1) (h9 : Nat.card (T 1) ≤ 4) (h12 : Nat.card (T 2) ≤ 39)
    (h18 : Nat.card (T 3) ≤ 13) (h27 : Nat.card (T 4) ≤ 742) :
    (orbitProfileWords (fun t : Σ i, T i => profileWidth t.1) 39 39).card ≤ 85316 := by
  classical
  let m := Nat.card (T 5)
  have hcap (i : Fin 6) : Fintype.card (T i) ≤ cap m i := by
    rw [Fintype.card_eq_nat_card]
    fin_cases i
    · exact h4
    · exact h9
    · exact h12
    · exact h18
    · exact h27
    · exact le_rfl
  have h := card_orbitProfileWords_le (fun t : Σ i, T i => profileWidth t.1) (budget m) (N := 39)
    (by simp [budget, base]) (fun n hn hp => ?_) 39 39 le_rfl
  · exact h
  · rw [Fintype.sum_sigma]
    simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]
    exact (sum_le_sum (fun i _ => Nat.mul_le_mul_right _ (hcap i))).trans
      (numerical_steps m ⟨n, by omega⟩ hp)

theorem stabilizer_profile_mover_budget :
    g 324 * (85316 * Nat.card {t : Equiv.Perm (Fin 40) // orderOf t = 2}) ≤
      1161508619548122312380923414540455936 := by
  let f (t : {t : Equiv.Perm (Fin 40) // orderOf t = 2}) : Order5616.Involution 40 :=
    ⟨t.val, (congrArg (fun n : ℕ => t.val ^ n) t.property.symm).trans (pow_orderOf_eq_one _)⟩
  have h := (Nat.card_le_card_of_injective f (fun _ _ he => Subtype.ext (congrArg (fun t : Order5616.Involution 40 => t.val) he))).trans
    (Order5616.card_involution_le 40)
  exact (Nat.mul_le_mul g_three_hundred_twenty_four_le_187311 (Nat.mul_le_mul_left 85316 h)).trans_eq
    (by decide +kernel)

end Erdos1160.Order12960
