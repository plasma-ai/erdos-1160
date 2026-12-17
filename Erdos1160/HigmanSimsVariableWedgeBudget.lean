module

public import Erdos1160.HigmanSimsVariableWedgeIsotropic
public import Erdos1160.HigmanSimsTwoWedgeLeastCore

/-!
# Choosing the wedge count under the triangular least-core gap
-/

@[expose] public section
set_option autoImplicit false

namespace Erdos1160.Higman

/-- The product divided by its leading power of two is at most
three times (1 - 2^(-b)) at every positive b. -/
private theorem isotropicFactor_scaled (k : ℕ) :
    simsIsotropicFactor (k + 1) * 2 ^ (k + 1) + 3 * 2 ^ ((k + 2).choose 2) ≤
      3 * 2 ^ (k + 1) * 2 ^ ((k + 2).choose 2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    let X := 2 ^ (k + 1)
    let Y := 2 ^ ((k + 2).choose 2)
    let F := simsIsotropicFactor (k + 1)
    change F * X + 3 * Y ≤ 3 * X * Y at ih
    have h := Nat.mul_le_mul_left (2 * (2 * X + 1)) ih
    have hX : 2 ^ (k + 2) = 2 * X := pow_succ' _ _
    have hY : 2 ^ ((k + 3).choose 2) = 2 * X * Y := by
      rw [Nat.choose_succ_succ' (k + 2) 1, Nat.choose_one_right, pow_add, hX]
    change (2 ^ (k + 2) + 1) * F * 2 ^ (k + 2) + 3 * 2 ^ ((k + 3).choose 2) ≤
      3 * 2 ^ (k + 2) * 2 ^ ((k + 3).choose 2)
    rw [hX, hY]
    nlinarith only [h, Nat.zero_le Y]

theorem simsIsotropicFactor_le_three_mul (k : ℕ) :
    simsIsotropicFactor (k + 1) ≤ 3 * 2 ^ ((k + 2).choose 2) := by
  have h := isotropicFactor_scaled k
  refine Nat.le_of_mul_le_mul_right (show _ * 2 ^ (k + 1) ≤ _ * 2 ^ (k + 1) from ?_) (by positivity)
  nlinarith only [h, Nat.zero_le (3 * 2 ^ ((k + 2).choose 2))]

/-- Choose the least b=k+1 with enough incidence gain. The preceding value
bounds the cost of storing the k wedges, even when b grows with the profile. -/
theorem exists_simsWedgeCount_of_triangular_gap {r t : ℕ} (ht : 2 ≤ t)
    (hgap : r + 4 ≤ t.choose 2) :
    ∃ k : ℕ, r + (k + 2).choose 2 + 4 ≤ (k + 1) * t ∧ k * t ≤ 2 * (r + 4) := by
  classical
  have htwo (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
    have hdiv : 2 ∣ n * (n - 1) := by
      rcases n with _ | n
      · simp
      · rw [Nat.add_sub_cancel, Nat.mul_comm]
        exact Nat.two_dvd_mul_add_one n
    rw [Nat.choose_two_right, Nat.mul_comm 2, Nat.div_mul_cancel hdiv]
  let P (b : ℕ) := r + (b + 1).choose 2 + 4 ≤ b * t
  have hex : ∃ b : ℕ, P b := by
    refine ⟨t - 1, ?_⟩
    dsimp [P]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t), Nat.mul_comm (t - 1) t, ← htwo t]
    omega
  let b := Nat.find hex
  have hb : P b := Nat.find_spec hex
  have hbt : b ≤ t - 1 := by
    apply Nat.find_min'
    dsimp [P]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t), Nat.mul_comm (t - 1) t, ← htwo t]
    omega
  have hbpos : 0 < b := by
    by_contra! he
    have hb0 : b = 0 := by omega
    simp [P, hb0] at hb
  let k := b - 1
  have hk : k + 1 = b := Nat.sub_add_cancel hbpos
  have hprev : ¬ P k := Nat.find_min hex (by dsimp [k]; omega)
  have hprod : 2 * (k + 1).choose 2 ≤ k * t := by
    rw [htwo, Nat.add_sub_cancel, Nat.mul_comm]
    exact Nat.mul_le_mul_left k (by omega)
  refine ⟨k, ?_, ?_⟩
  · change P (k + 1)
    rwa [hk]
  · dsimp only [P] at hprev
    omega

/-- The variable row code adds at most m squared plus 16m bits. -/
theorem simsWedgeCount_overhead_le {m d r s k : ℕ} (hr : d + r ≤ m)
    (hk : k * (s - 1) ≤ 2 * (r + 4)) :
    2 * k * d * (s - 2) ≤ m ^ 2 + 16 * m := by
  have hq : k * (s - 2) ≤ 2 * (r + 4) :=
    (Nat.mul_le_mul_left _ (by omega : s - 2 ≤ s - 1)).trans hk
  have hp := Nat.mul_le_mul_left (2 * d) hq
  have hs := Nat.pow_le_pow_left hr 2
  have hd : d ≤ m := by omega
  have hfour : 4 * d * r ≤ (d + r)^2 := by
    rcases le_total d r with h | h
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith only [Nat.zero_le (j ^ 2)]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
      nlinarith only [Nat.zero_le (j ^ 2)]
  nlinarith only [hp, hs, hfour, hd]

/-- The 2m²+7m metadata count includes both rank and cutoff. -/
theorem simsVariableWedgeExponent_le_higman {m : ℕ} (hm : 100 ≤ m) :
    (2 / 27 : ℝ) * m ^ 3 - 5 * m ^ 2 + m ^ 2 + (m ^ 2 + 16 * m) +
      (2 * m ^ 2 + 7 * m) ≤ higmanExponent (m + 1) - m := by
  unfold higmanExponent
  push_cast
  have hm' : (100 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith only [mul_nonneg (sub_nonneg.mpr hm') (show (0 : ℝ) ≤ m by positivity), hm']

end Erdos1160.Higman
