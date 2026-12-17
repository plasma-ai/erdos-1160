module

public import Erdos1160.Hypotheses
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Cost of specifying a scalar map of rank `a`, less the Jacobi rank that remains
after fixing the identity columns in the second layer. -/
noncomputable def shallowJacobiCharge (k a : ℕ) : ℝ :=
  let d := 2 * k
  let r := k - 3
  (a : ℝ) * r + a * ((d : ℝ) + r) -
    ((d.choose 3 : ℝ) - ((d - a).choose 3 : ℝ))

/-- Cost on the exponent-`3k` shape with rank `2k`, second rank `k-3`, and
three subsequent layers of height one. The chosen scalar map supplies the
leading mixed digits. The two later breadth credits are included. -/
noncomputable def shallowJacobiExponent (k s F a : ℕ) : ℝ :=
  let d := 2 * k
  let r := k - 3
  (((d.choose 2 : ℝ) - r) + d) * k + 3 * (r : ℝ) + 3 +
    2 * (F : ℝ) + 3 * s - 2 * ((d - s).choose 2 : ℝ) + shallowJacobiCharge k a

private theorem charge_step {k a : ℕ} (hk : 12 ≤ k) (ha : a + 1 ≤ k - 3) :
    shallowJacobiCharge k (a + 1) ≤ shallowJacobiCharge k a := by
  let q := 2 * k - (a + 1)
  have hq : k ≤ q := by dsimp [q]; omega
  have he : 2 * k - a = q + 1 := by dsimp [q]; omega
  have hbin := Nat.choose_le_choose 2 hq
  have hreal : ((k.choose 2 : ℕ) : ℝ) ≤ q.choose 2 := by exact_mod_cast hbin
  rw [Nat.cast_choose_two] at hreal
  have hkr : (12 : ℝ) ≤ k := by exact_mod_cast hk
  dsimp only [shallowJacobiCharge]
  rw [he, Nat.choose_succ_succ]
  change _ ≤ _ + _ - (_ - (↑(q.choose 2 + q.choose 3) : ℝ))
  rw [Nat.cast_add, Nat.cast_sub (by omega : 3 ≤ k)]
  push_cast
  nlinarith only [hreal, mul_nonneg (by linarith : 0 ≤ (k : ℝ) - 12)
    (show (0 : ℝ) ≤ k by positivity)]

private theorem charge_antitone {k b a : ℕ} (hk : 12 ≤ k) (hba : b ≤ a) (ha : a ≤ k - 3) :
    shallowJacobiCharge k a ≤ shallowJacobiCharge k b := by
  induction a, hba using Nat.le_induction with
  | base => exact le_rfl
  | succ a _ ih => exact (charge_step hk ha).trans (ih (by omega))

private theorem jacobi_one {k : ℕ} (hk : 3 ≤ k) :
    shallowJacobiCharge k 1 = -2 * (k : ℝ) ^ 2 + 7 * k - 7 := by
  have he : 2 * k = (2 * k - 1) + 1 := by omega
  have hb : (2 * k).choose 3 = (2 * k - 1).choose 2 + (2 * k - 1).choose 3 := by
    conv_lhs => rw [he, Nat.choose_succ_succ]
  dsimp only [shallowJacobiCharge]
  rw [hb, Nat.cast_add, Nat.cast_choose_two, Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_sub hk]
  push_cast
  ring

private theorem jacobi_two {k : ℕ} (hk : 3 ≤ k) :
    shallowJacobiCharge k 2 = -4 * (k : ℝ) ^ 2 + 16 * k - 16 := by
  have he : 2 * k = (2 * k - 1) + 1 := by omega
  have he' : 2 * k - 1 = (2 * k - 2) + 1 := by omega
  have hb : (2 * k).choose 3 =
      (2 * k - 1).choose 2 + ((2 * k - 2).choose 2 + (2 * k - 2).choose 3) := by
    calc
      _ = (2 * k - 1).choose 2 + (2 * k - 1).choose 3 := by
        conv_lhs => rw [he, Nat.choose_succ_succ]
      _ = _ := by congr 1; conv_lhs => rw [he', Nat.choose_succ_succ]
  dsimp only [shallowJacobiCharge]
  rw [hb]
  push_cast
  rw [Nat.cast_choose_two, Nat.cast_choose_two,
    Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_sub (by omega : 2 ≤ 2 * k), Nat.cast_sub hk]
  push_cast
  ring

private theorem exponent_le_of_core {k s F a : ℕ} {u : ℝ} (hk : 3 ≤ k)
    (hF : F ≤ s * (k - 3)) (hs : (s : ℝ) ≤ u) (hu : u ≤ k) :
    shallowJacobiExponent k s F a ≤
      2 * (k : ℝ) ^ 3 + 6 * k - 6 + 2 * u * (k - 3) + 3 * u -
        (2 * k - u) * (2 * k - u - 1) + shallowJacobiCharge k a := by
  have hsk : s ≤ k := by exact_mod_cast hs.trans hu
  have hkr : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hFr : (F : ℝ) ≤ (s : ℝ) * (k - 3) := by
    have hf : (F : ℝ) ≤ (s : ℝ) * (↑(k - 3) : ℝ) := by exact_mod_cast hF
    simpa only [Nat.cast_sub hk, Nat.cast_ofNat] using hf
  dsimp only [shallowJacobiExponent]
  rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_sub (by omega : s ≤ 2 * k), Nat.cast_sub hk]
  push_cast
  nlinarith only [hFr, hs, mul_nonneg (sub_nonneg.mpr hs) (by linarith : 0 ≤ (k : ℝ) - 3),
    mul_nonneg (sub_nonneg.mpr hs) (by linarith : 0 ≤ 4 * (k : ℝ) - s - u - 1)]

/-- Either shallow Jacobi branch leaves at least a quarter of `k²` bits
for the outer profile count at every `k ≥ 256`. -/
theorem shallowJacobiExponent_add_margin_le {k s F a : ℕ} (hk : 256 ≤ k)
    (hF : F ≤ s * (k - 3)) (ha : a ≤ k - 3)
    (hcase : (2 ≤ a ∧ s ≤ (k - 3) + 1) ∨ (a = 1 ∧ 3 * s ≤ 2 * k)) :
    shallowJacobiExponent k s F a + (k : ℝ) ^ 2 / 4 ≤
      higmanExponent (3 * k + 1) - 3 * k := by
  have hkr : (256 : ℝ) ≤ k := by exact_mod_cast hk
  have hsq := mul_nonneg (show 0 ≤ (k : ℝ) - 256 by linarith) (show (0 : ℝ) ≤ k by positivity)
  rcases hcase with ⟨ha₂, hs⟩ | ⟨rfl, hs⟩
  · have h := exponent_le_of_core (a := a) (by omega : 3 ≤ k) hF
      (show (s : ℝ) ≤ k by exact_mod_cast (show s ≤ k by omega)) le_rfl
    have hj := charge_antitone (by omega : 12 ≤ k) ha₂ ha
    rw [jacobi_two (by omega)] at hj
    unfold higmanExponent
    push_cast
    nlinarith only [h, hj, hsq, hkr]
  · have hs' : (3 : ℝ) * s ≤ 2 * k := by exact_mod_cast hs
    have h := exponent_le_of_core (a := 1) (by omega : 3 ≤ k) hF
      (show (s : ℝ) ≤ 2 * k / 3 by linarith) (by linarith : 2 * (k : ℝ) / 3 ≤ k)
    rw [jacobi_one (by omega)] at h
    unfold higmanExponent
    push_cast
    nlinarith only [h, hsq, hkr]

/-- Integer bit allowance for the outer profile at exponent `3k`, rank `2k`
and cutoff five. -/
def shallowJacobiOuterBits (k : ℕ) : ℕ :=
  9 * k + 4 + Nat.clog 2 (2 * k + 1) + 4 * k * Nat.clog 2 (3 * k)

/-- The full numerical prefactor in the profile union fits the bit allowance. -/
theorem shallowJacobi_outer_factor_le {k : ℕ} (hk : 0 < k) :
    2 ^ (3 * k - 1) * (2 ^ (3 * k + 5) * ((2 * k + 1) *
      ((3 * k) ^ (2 * k + 2 * (3 * k - 2 * k)) * 2 ^ (3 * k)))) ≤
      2 ^ shallowJacobiOuterBits k := by
  have hd := Nat.le_pow_clog (by decide : 1 < 2) (2 * k + 1)
  have hm := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (3 * k)) (4 * k)
  rw [show 2 * k + 2 * (3 * k - 2 * k) = 4 * k by omega]
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul hd
    (Nat.mul_le_mul_right _ hm)))).trans_eq ?_
  rw [← pow_mul]
  simp only [← pow_add]
  congr 1
  unfold shallowJacobiOuterBits
  rw [Nat.mul_comm (Nat.clog 2 (3 * k)) (4 * k)]
  omega

private theorem clog_three_mul_le {k : ℕ} (hk : 512 ≤ k) :
    32 * Nat.clog 2 (3 * k) ≤ k := by
  have hblock (j : ℕ) (hj : 16 ≤ j) : 96 * j + 93 ≤ 2 ^ j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j _ ih => rw [pow_succ]; omega
  have hb := hblock (k / 32) (by omega)
  have hc := Nat.clog_le_of_le_pow (show 3 * k ≤ 2 ^ (k / 32) by omega)
  omega

private theorem shallowJacobiOuterBits_add_rank_le_quarter {k : ℕ} (hk : 512 ≤ k) :
    (shallowJacobiOuterBits k : ℝ) + Nat.clog 2 (k - 3 + 1) ≤ (k : ℝ) ^ 2 / 4 := by
  have hr : (Nat.clog 2 (k - 3 + 1) : ℝ) ≤ Nat.clog 2 (3 * k) := by
    exact_mod_cast Nat.clog_mono_right 2 (show k - 3 + 1 ≤ 3 * k by omega)
  have hm : (32 : ℝ) * Nat.clog 2 (3 * k) ≤ k := by exact_mod_cast clog_three_mul_le hk
  have hd : (Nat.clog 2 (2 * k + 1) : ℝ) ≤ Nat.clog 2 (3 * k) := by
    exact_mod_cast Nat.clog_mono_right 2 (show 2 * k + 1 ≤ 3 * k by omega)
  have hkr : (512 : ℝ) ≤ k := by exact_mod_cast hk
  unfold shallowJacobiOuterBits
  push_cast
  nlinarith only [hd, hr, hm, hkr,
    mul_nonneg (show (0 : ℝ) ≤ k by positivity) (sub_nonneg.mpr hm),
    mul_nonneg (show (0 : ℝ) ≤ k by positivity) (show 0 ≤ (k : ℝ) - 512 by linarith)]

/-- After paying for the outer profile, either Jacobi branch fits the adjacent
Higman exponent for every `k ≥ 512`. -/
theorem shallowJacobiExponent_add_outer_le {k s F a : ℕ} (hk : 512 ≤ k)
    (hF : F ≤ s * (k - 3)) (ha : a ≤ k - 3)
    (hcase : (2 ≤ a ∧ s ≤ (k - 3) + 1) ∨ (a = 1 ∧ 3 * s ≤ 2 * k)) :
    shallowJacobiExponent k s F a + shallowJacobiOuterBits k ≤
      higmanExponent (3 * k + 1) - 3 * k :=
  (add_le_add_right ((show (shallowJacobiOuterBits k : ℝ) ≤
    shallowJacobiOuterBits k + (Nat.clog 2 (k - 3 + 1) : ℝ) from le_add_of_nonneg_right (by positivity)).trans
    (shallowJacobiOuterBits_add_rank_le_quarter hk)) _).trans
    (shallowJacobiExponent_add_margin_le (by omega) hF ha hcase)

/-- The same budget includes a choice among the `r + 1` possible scalar ranks. -/
theorem shallowJacobiExponent_add_outer_and_rank_le {k s F a : ℕ} (hk : 512 ≤ k)
    (hF : F ≤ s * (k - 3)) (ha : a ≤ k - 3)
    (hcase : (2 ≤ a ∧ s ≤ (k - 3) + 1) ∨ (a = 1 ∧ 3 * s ≤ 2 * k)) :
    shallowJacobiExponent k s F a + shallowJacobiOuterBits k + Nat.clog 2 (k - 3 + 1) ≤
      higmanExponent (3 * k + 1) - 3 * k := by
  rw [add_assoc]
  exact (add_le_add_right (shallowJacobiOuterBits_add_rank_le_quarter hk) _).trans
    (shallowJacobiExponent_add_margin_le (by omega) hF ha hcase)

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.shallowJacobiExponent_add_outer_and_rank_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.shallowJacobiExponent_add_outer_and_rank_le
