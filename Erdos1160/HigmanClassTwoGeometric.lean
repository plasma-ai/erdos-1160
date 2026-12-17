module

public import Erdos1160.HigmanClassTwoContribution
public import Erdos1160.HigmanGeometricCardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

private theorem twice_triangular (d : ℕ) : 2 * (d * (d + 1) / 2) = d * (d + 1) := by
  have h : d * (d + 1) % 2 = 0 := by
    rw [Nat.mul_mod]
    by_cases h : d % 2 = 0
    · simp [h]
    · have h' : (d + 1) % 2 = 0 := by omega
      simp [h']
  omega

private theorem highFixed_exp_le (d k f : ℕ) (hf : f ≤ d) (hk : 4 ≤ k) :
    2 * f * (d - f) + (d - f) * (d - f) + k * (d * (f + 1) / 2) ≤ k * (d * (d + 1) / 2) := by
  let r := d - f
  let C := d * (f + 1) / 2
  let D := d * (d + 1) / 2
  change 2 * f * r + r * r + k * C ≤ k * D
  have hr : f + r = d := Nat.add_sub_of_le hf
  have hd := twice_triangular d
  have hc : 2 * C ≤ d * (f + 1) := by
    change 2 * (d * (f + 1) / 2) ≤ d * (f + 1)
    omega
  have hsum : d * r + d * (f + 1) = d * (d + 1) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have hCD : d * r + 2 * C ≤ 2 * D := by
    change 2 * D = d * (d + 1) at hd
    omega
  have hle : C ≤ D := by omega
  have ht : d * r ≤ 2 * (D - C) := by omega
  have htr : 2 * d * r ≤ k * (D - C) := by
    calc
      _ = 2 * (d * r) := Nat.mul_assoc ..
      _ ≤ 2 * (2 * (D - C)) := Nat.mul_le_mul_left _ ht
      _ = 4 * (D - C) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hk
  have hquad : 2 * f * r + r * r ≤ 2 * d * r := by
    calc
      _ ≤ 2 * f * r + 2 * r * r := Nat.add_le_add_left
        (Nat.mul_le_mul_right r (Nat.le_mul_of_pos_left r (by decide))) _
      _ = 2 * (f + r) * r := by ring
      _ = _ := by rw [hr]
  calc
    _ ≤ k * (D - C) + k * C := Nat.add_le_add_right (hquad.trans htr) _
    _ = _ := by rw [← Nat.mul_add, Nat.sub_add_cancel hle]

private theorem lowFixed_eigenspace_exp_le (d f : ℕ) :
    d * ((d - f) / 2 + 1) / 2 ≤ d * (d + 2) / 4 := by
  let C := d * ((d - f) / 2 + 1) / 2
  have hq : 2 * ((d - f) / 2 + 1) ≤ d + 2 := by omega
  have hx : 2 * C ≤ d * ((d - f) / 2 + 1) := by
    change 2 * (d * ((d - f) / 2 + 1) / 2) ≤ _
    omega
  have hC : C * 4 ≤ d * (d + 2) := by
    calc
      _ = 2 * (2 * C) := by ring
      _ ≤ 2 * (d * ((d - f) / 2 + 1)) := Nat.mul_le_mul_left _ hx
      _ = d * (2 * ((d - f) / 2 + 1)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hq
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr hC

/-- Separate the high and low fixed-space contributions to the Burnside average. -/
theorem quadraticKernelSumBound_div_le_geometric (d k : ℕ) (hk : 4 ≤ k) :
    quadraticKernelSumBound d k / glCard d ≤
      16 * (d + 1) * 2 ^ (k * (d * (d + 1) / 2) - d * d) + d * 2 ^ (k * (d * (d + 2) / 4)) := by
  let D := d * (d + 1) / 2
  let G := glCard d
  let U := 16 * 2 ^ (k * D - d * d)
  let L := 2 ^ (k * (d * (d + 2) / 4))
  have hD : d * d ≤ k * D := by
    have hd : 2 * D = d * (d + 1) := twice_triangular d
    have h₁ : d * d ≤ 4 * D := by nlinarith
    exact h₁.trans (Nat.mul_le_mul_right _ hk)
  have hscale : 4 * 2 ^ (k * D) ≤ U * G := by
    have hx : (k * D - d * d) + d * d = k * D := Nat.sub_add_cancel hD
    calc
      _ = (4 * 2 ^ (k * D - d * d)) * 2 ^ (d * d) := by
        rw [Nat.mul_assoc, ← pow_add, hx]
      _ ≤ (4 * 2 ^ (k * D - d * d)) * (4 * G) :=
        Nat.mul_le_mul_left _ (pow_sq_le_four_mul_glCard d)
      _ = _ := by unfold U; ring
  have hid : gaussCard D k ≤ U * G := by
    apply (gaussCard_le_four_pow D k).trans
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left k (Nat.sub_le D k)))).trans hscale
  let row (f : Fin d) :=
    min G (gaussCard d f * (2 ^ (f * (d - f)) * glCard (d - f))) *
      min (gaussCard D k) (quadraticNonidentityKernelBound d k f)
  have hrow (f : Fin d) : row f ≤ (U + L) * G := by
    let r := d - f.val
    let s := max f.val (r / 2)
    have hleft := min_le_right G (gaussCard d f * (2 ^ (f * r) * glCard r))
    have hright : min (gaussCard D k) (quadraticNonidentityKernelBound d k f) ≤ 2 ^ (k * (d * (s + 1) / 2)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    by_cases hs : r / 2 ≤ f.val
    · have hS : s = f.val := max_eq_left hs
      have hbound : gaussCard d f * (2 ^ (f * r) * glCard r) ≤ 4 * 2 ^ (2 * f.val * r + r * r) := by
        calc
          _ ≤ (4 * 2 ^ (f.val * r)) * (2 ^ (f.val * r) * 2 ^ (r * r)) :=
            Nat.mul_le_mul (gaussCard_le_four_pow d f) (Nat.mul_le_mul_left _ (glCard_le r))
          _ = 4 * 2 ^ (2 * f.val * r + r * r) := by
            rw [show 2 * f.val * r + r * r = f.val * r + (f.val * r + r * r) by ring]
            rw [pow_add, pow_add, Nat.mul_assoc]
      have hprod : row f ≤ 4 * 2 ^ (2 * f.val * r + r * r + k * (d * (f.val + 1) / 2)) := by
        calc
          _ ≤ (4 * 2 ^ (2 * f.val * r + r * r)) * 2 ^ (k * (d * (s + 1) / 2)) :=
            Nat.mul_le_mul (hleft.trans hbound) hright
          _ = _ := by rw [hS, Nat.mul_assoc, ← pow_add]
      have he := highFixed_exp_le d k f (Nat.le_of_lt f.isLt) hk
      have hu := (hprod.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he))).trans hscale
      exact hu.trans (Nat.mul_le_mul_right G (Nat.le_add_right U L))
    · have hS : s = r / 2 := max_eq_right (Nat.le_of_lt (lt_of_not_ge hs))
      have hc : d * (s + 1) / 2 ≤ d * (d + 2) / 4 := by
        rw [hS]
        exact lowFixed_eigenspace_exp_le d f
      have hprod : row f ≤ G * L := Nat.mul_le_mul (min_le_left _ _)
        (hright.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hc)))
      exact hprod.trans (by rw [Nat.mul_comm G L]; exact Nat.mul_le_mul_right G (Nat.le_add_left L U))
  have hsum : quadraticKernelSumBound d k ≤ (U + d * (U + L)) * G := by
    change gaussCard D k + (∑ f : Fin d, row f) ≤ _
    calc
      _ ≤ U * G + ∑ _ : Fin d, (U + L) * G := Nat.add_le_add hid (Finset.sum_le_sum fun f _ => hrow f)
      _ = _ := by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin]; ring
  let : Finite (AddAut (Fin d → ZMod 2)) := finite_addAut d
  have hpos : 0 < G := by
    change 0 < glCard d
    rw [← card_addAut_eq_glCard]
    exact Nat.card_pos
  have h := Nat.div_le_div_right (c := G) hsum
  rw [Nat.mul_div_cancel _ hpos] at h
  change quadraticKernelSumBound d k / G ≤ 16 * (d + 1) * 2 ^ (k * D - d * d) + d * L
  exact h.trans_eq (by unfold U; ring)

/-- The geometric bound for the actual average when the quotient dimension is at least four. -/
theorem quadraticInvariantKernelSum_div_le_geometric (d k : ℕ) (hk : 4 ≤ k) :
    quadraticInvariantKernelSum d k / glCard d ≤
      16 * (d + 1) * 2 ^ (k * (d * (d + 1) / 2) - d * d) + d * 2 ^ (k * (d * (d + 2) / 4)) :=
  (Nat.div_le_div_right (quadraticInvariantKernelSum_le_split_bound d k)).trans
    (quadraticKernelSumBound_div_le_geometric d k hk)

/-- Small quotients are bounded directly by the unrestricted Gaussian count. -/
theorem quadraticInvariantKernelSum_div_le_geometric_small (d k : ℕ) (hk : k < 4) :
    quadraticInvariantKernelSum d k / glCard d ≤ 4 * 2 ^ (3 * (d * (d + 1) / 2)) := by
  classical
  let D := d * (d + 1) / 2
  let G := AddAut (Fin d → ZMod 2)
  let : Finite G := finite_addAut d
  let : Fintype G := Fintype.ofFinite G
  have hsum : quadraticInvariantKernelSum d k ≤ gaussCard D k * glCard d := by
    change (∑ A : G, Nat.card (InvariantQuadraticKernel d k A)) ≤ _
    calc
      _ ≤ ∑ _ : G, gaussCard D k := Finset.sum_le_sum fun A _ => card_invariantQuadraticKernel_le_gauss d k A
      _ = _ := by
        rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, ← Nat.card_eq_fintype_card,
          show Nat.card G = glCard d from card_addAut_eq_glCard d, Nat.mul_comm]
  have hpos : 0 < glCard d := (card_addAut_eq_glCard d) ▸ Nat.card_pos
  have h := Nat.div_le_div_right (c := glCard d) hsum
  rw [Nat.mul_div_cancel _ hpos] at h
  have he : k * (D - k) ≤ 3 * D :=
    (Nat.mul_le_mul_left k (Nat.sub_le D k)).trans (Nat.mul_le_mul_right D (by omega))
  exact h.trans ((gaussCard_le_four_pow D k).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.quadraticInvariantKernelSum_div_le_geometric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.quadraticInvariantKernelSum_div_le_geometric
