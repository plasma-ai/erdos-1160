module

public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos1160

private theorem table255_identityCheck :
    ∀ d : Fin 256, (255 - d.val) * (d.val * (d.val + 1) / 2 - (255 - d.val)) ≤
      d.val * d.val + 1199856 := by decide +kernel

private theorem table255_highFixedCheck :
    ∀ d : Fin 256, (255 - d.val) * (d.val * d.val / 2) ≤ (d.val - 1) ^ 2 + 1199856 := by
  decide +kernel

private theorem table255_smallKernelCheck :
    ∀ d : Fin 256, 255 - d.val < 4 → (255 - d.val) * (d.val * d.val / 2) ≤ 1199856 := by
  decide +kernel

private theorem table255_lowFixedCheck :
    ∀ d : Fin 256, (255 - d.val) * (d.val * (d.val / 2 + 1) / 2) ≤ 1199856 := by
  decide +kernel

private theorem highFixedEndpoint {d k f : ℕ} (hf : f < d) (hk : 4 ≤ k) :
    k * (d * (f + 1) / 2) + (d - 1) ^ 2 ≤ k * (d * d / 2) + f ^ 2 := by
  let g := d - 1
  have hfd : f ≤ g := by dsimp [g]; omega
  let x := g - f
  have hfx : f + x = g := Nat.add_sub_of_le hfd
  have hsum : f + 1 + x = d := by dsimp [g] at hfx; omega
  have hfloors : d * (f + 1) / 2 + d * x / 2 ≤ d * d / 2 := calc
    _ ≤ (d * (f + 1) + d * x) / 2 := Nat.div_add_div_le_add_div ..
    _ = _ := by rw [← Nat.mul_add, hsum]
  have hsq : g ^ 2 = f ^ 2 + (g + f) * x := by rw [← hfx]; ring
  have hlower : g * x ≤ 2 * (d * x / 2) := by
    by_cases hx : x = 0
    · simp [hx]
    have hmod := Nat.mod_lt (d * x) (by decide : 0 < 2)
    have hdecomp := Nat.mod_add_div (d * x) 2
    have hd : d = g + 1 := by dsimp [g]; omega
    have hprod : d * x = g * x + x := by nth_rw 1 [hd]; rw [Nat.add_mul, Nat.one_mul]
    omega
  have hdiff : (g + f) * x ≤ k * (d * x / 2) := calc
    _ ≤ (g + g) * x := Nat.mul_le_mul_right _ (Nat.add_le_add_left hfd _)
    _ = 2 * (g * x) := by ring
    _ ≤ 2 * (2 * (d * x / 2)) := Nat.mul_le_mul_left _ hlower
    _ = 4 * (d * x / 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hk
  change k * (d * (f + 1) / 2) + g ^ 2 ≤ _
  rw [hsq]
  calc
    _ ≤ k * (d * (f + 1) / 2) + (f ^ 2 + k * (d * x / 2)) :=
      Nat.add_le_add_left (Nat.add_le_add_left hdiff _) _
    _ = k * (d * (f + 1) / 2 + d * x / 2) + f ^ 2 := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ hfloors) _

/-- The row-255 identity term fits the chosen exponent after the general linear group factor. -/
theorem table255_burnside_identity_exp {d : ℕ} (hd : d ≤ 255) :
    (255 - d) * (d * (d + 1) / 2 - (255 - d)) ≤ d * d + 1199856 :=
  table255_identityCheck ⟨d, Nat.lt_succ_of_le hd⟩

/-- Every row-255 nonidentity fixed-space term fits the same exponent. -/
theorem table255_burnside_nonidentity_exp {d f : ℕ} (hd : d ≤ 255) (hf : f < d) :
    2 * f * (d - f) + (d - f) ^ 2 +
      (255 - d) * (d * (max f ((d - f) / 2) + 1) / 2) ≤ d * d + 1199856 := by
  let k := 255 - d
  have hfd : f ≤ d := Nat.le_of_lt hf
  have hfd' : f + (d - f) = d := Nat.add_sub_of_le hfd
  have hsq : 2 * f * (d - f) + (d - f) ^ 2 + f ^ 2 = d * d := by
    calc
      _ = (f + (d - f)) ^ 2 := by ring
      _ = _ := by rw [hfd', pow_two]
  change 2 * f * (d - f) + (d - f) ^ 2 +
    k * (d * (max f ((d - f) / 2) + 1) / 2) ≤ _
  by_cases hfixed : (d - f) / 2 ≤ f
  · rw [max_eq_left hfixed]
    by_cases hk : 4 ≤ k
    · have h := highFixedEndpoint hf hk
      have hcheck := table255_highFixedCheck ⟨d, Nat.lt_succ_of_le hd⟩
      change k * (d * d / 2) ≤ (d - 1) ^ 2 + 1199856 at hcheck
      omega
    · have hcheck := table255_smallKernelCheck ⟨d, Nat.lt_succ_of_le hd⟩ (Nat.lt_of_not_ge hk)
      have hle : d * (f + 1) / 2 ≤ d * d / 2 :=
        Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hf))
      have h := (Nat.mul_le_mul_left k hle).trans hcheck
      omega
  · rw [max_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge hfixed))]
    have hr : (d - f) / 2 ≤ d / 2 := Nat.div_le_div_right (Nat.sub_le _ _)
    have hle : d * ((d - f) / 2 + 1) / 2 ≤ d * (d / 2 + 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hr 1))
    have h := (Nat.mul_le_mul_left k hle).trans
      (table255_lowFixedCheck ⟨d, Nat.lt_succ_of_le hd⟩)
    omega

end Erdos1160

/-- info: 'Erdos1160.table255_burnside_identity_exp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.table255_burnside_identity_exp
/-- info: 'Erdos1160.table255_burnside_nonidentity_exp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.table255_burnside_nonidentity_exp
