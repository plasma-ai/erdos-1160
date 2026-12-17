module

public import Erdos1160.HigmanNoncentralCyclicThirdLayerCount
public import Erdos1160.NoncentralCyclicThirdLayer
public import Erdos1160.ThirdLayerWordLifts

import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement BigOperators

namespace Erdos1160.Higman

variable {G : Type*} [Group G]

private theorem binary_pow_add {z : G} (hz : z ^ 2 = 1) (a b : ZMod 2) :
    z ^ (a + b).val = z ^ a.val * z ^ b.val := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl
  · change z ^ 0 = z ^ 0 * z ^ 0
    simp
  · change z ^ 1 = z ^ 0 * z ^ 1
    simp
  · change z ^ 1 = z ^ 1 * z ^ 0
    simp
  · change z ^ 0 = z ^ 1 * z ^ 1
    simpa only [pow_zero, pow_one, pow_two] using hz.symm

/-- A binary power of an involution is its own inverse. -/
theorem involution_binaryPow_inv {z : G} (hz : z ^ 2 = 1) (a : ZMod 2) :
    (z ^ a.val)⁻¹ = z ^ a.val := by
  rcases zmod_two_cases a with rfl | rfl
  · change (z ^ 0)⁻¹ = z ^ 0
    simp
  · change (z ^ 1)⁻¹ = z ^ 1
    rw [pow_one]
    exact inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hz)

/-- Powers indexed by a binary bit distinguish the identity and a nonidentity element. -/
theorem binaryPow_injective {z : G} (hz : z ≠ 1) :
    Function.Injective (fun a : ZMod 2 => z ^ a.val) := by
  intro a b hab
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl
  · rfl
  · change z ^ 0 = z ^ 1 at hab
    rw [pow_zero, pow_one] at hab
    exact (hz hab.symm).elim
  · change z ^ 1 = z ^ 0 at hab
    rw [pow_zero, pow_one] at hab
    exact (hz hab).elim
  · rfl

private theorem bitWord_eq_binary_pow {z : G} (hz : z ^ 2 = 1) {k : ℕ}
    (x : Fin k → G) (u b : Fin k → ZMod 2)
    (hx : ∀ j, u j ≠ 0 → x j = z ^ (b j).val) :
    bitWord x u = z ^ (∑ j, u j * b j).val := by
  induction k with
  | zero => simp [bitWord]
  | succ k ih =>
    rw [bitWord, Fin.sum_univ_succ, add_comm (u 0 * b 0), binary_pow_add hz]
    have hh := ih (x ∘ Fin.succ) (Fin.tail u) (Fin.tail b) (fun j => hx j.succ)
    rw [hh]
    congr 1
    have hbit : u 0 = 0 ∨ u 0 = 1 := (by decide +kernel : ∀ w : ZMod 2, w = 0 ∨ w = 1) (u 0)
    rcases hbit with he | he
    · simp [he]
    · rw [hx 0 (he ▸ one_ne_zero), he, one_mul]
      change (z ^ (b 0).val) ^ 1 = _
      rw [pow_one]

private def commutatorOnAbelianSecond (x : G)
    (hR : ∀ r t : exponentTwoLayer (⊤ : Subgroup G), Commute (r : G) (t : G)) :
    exponentTwoLayer (⊤ : Subgroup G) →* G where
  toFun r := ⁅x, (r : G)⁆
  map_one' := commutatorElement_one_right x
  map_mul' r t := by
    change ⁅x, (r : G) * t⁆ = ⁅x, (r : G)⁆ * ⁅x, (t : G)⁆
    have hu : ⁅x, (t : G)⁆ ∈ exponentTwoLayer (⊤ : Subgroup G) :=
      mem_sup_left (commutator_mem_commutator (mem_top x) (mem_top (t : G)))
    rw [commutatorElement_mul_right_eq_mul_conj]
    have he := (hR r ⟨⁅x, (t : G)⁆, hu⟩).eq
    change (r : G) * ⁅x, (t : G)⁆ = ⁅x, (t : G)⁆ * r at he
    rw [mul_assoc ⁅x, (r : G)⁆ (r : G), he]
    simp only [mul_assoc, mul_inv_cancel, mul_one]

/-- The chart equation for a nested commutator reduces to one binary sum
when the mixed terms used by its upper word all lie in the bottom involution. -/
private theorem chart_nested_commutator_eq {d k : ℕ} {c : NoncentralFourRelatorData d k}
    (T : NoncentralFourChart c G)
    (hR : ∀ r t : exponentTwoLayer (⊤ : Subgroup G), Commute (r : G) (t : G))
    (hy : ∀ j, T.y j ∈ exponentTwoLayer (⊤ : Subgroup G))
    (hz : ∀ j, T.z j ∈ exponentTwoLayer (⊤ : Subgroup G))
    (i : Fin d) (p : Idx d) (hp : p.val.1 < p.val.2)
    (ha : ∀ j, (c.coeff p).1 j ≠ 0 → c.action i j 1 = 0) :
    ⁅T.x i, ⁅T.x p.val.1, T.x p.val.2⁆⁆ =
      T.z 0 ^ ((∑ j, (c.coeff p).1 j * c.action i j 0) + (c.coeff p).2 1 * c.baseAction i).val := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let f := commutatorOnAbelianSecond (T.x i) hR
  let Y (j : Fin k) : R := ⟨T.y j, hy j⟩
  let Z (j : Fin 2) : R := ⟨T.z j, hz j⟩
  let u := (c.coeff p).1
  let b := (c.coeff p).2
  have hw : (bitWord Y u * bitWord Z b : R).val = ⁅T.x p.val.1, T.x p.val.2⁆ := by
    change R.subtype (bitWord Y u * bitWord Z b) = _
    rw [map_mul, map_bitWord_hom, map_bitWord_hom, T.upper_comm p hp]
    rfl
  change ⁅T.x i, ⁅T.x p.val.1, T.x p.val.2⁆⁆ = _
  rw [← hw, ← show f (bitWord Y u * bitWord Z b) = ⁅T.x i, (bitWord Y u * bitWord Z b : R).val⁆ from rfl,
    map_mul, map_bitWord_hom, map_bitWord_hom]
  have hY : bitWord (f ∘ Y) u = T.z 0 ^ (∑ j, u j * c.action i j 0).val := by
    apply bitWord_eq_binary_pow T.z0_square
    intro j hj
    change ⁅T.x i, T.y j⁆ = _
    rw [T.action_eq, bitWord]
    change (1 * T.z 1 ^ (c.action i j 1).val) * T.z 0 ^ (c.action i j 0).val = _
    rw [ha j hj, ZMod.val_zero, pow_zero, one_mul, one_mul]
  have hZ : bitWord (f ∘ Z) b = T.z 0 ^ (b 1 * c.baseAction i).val := by
    let a : Fin 2 → ZMod 2 := Fin.cons 0 (fun _ => c.baseAction i)
    have he := bitWord_eq_binary_pow T.z0_square (f ∘ Z) b a (fun j _ => by
      fin_cases j
      · change ⁅T.x i, T.z 0⁆ = (T.z 0) ^ 0
        have hce : Commute (T.x i) (T.z 0) := mem_center_iff.mp T.central_z0 _
        rw [hce.commutator_eq, pow_zero]
      · exact T.base_action_eq i)
    rw [he]
    simp [Fin.sum_univ_two, a]
  rw [hY, hZ, ← binary_pow_add T.z0_square]

/-- In the cyclic noncentral chart, Jacobi recovers the second bottom bit
of every strict upper-hyperplane relator. -/
theorem noncentralCyclicStrictBit_of_chart {d k : ℕ}
    {c : NoncentralFourRelatorData (d + 1) (k + 1)} (T : NoncentralFourChart c G)
    (hR : ∀ r t : exponentTwoLayer (⊤ : Subgroup G), Commute (r : G) (t : G))
    (hy : ∀ j, T.y j ∈ exponentTwoLayer (⊤ : Subgroup G))
    (hz : ∀ j, T.z j ∈ exponentTwoLayer (⊤ : Subgroup G))
    (hz0 : T.z 0 ≠ 1)
    (ha : ∀ i j, c.action i j 1 = if i = 0 ∧ j = 0 then 1 else 0)
    (hb : ∀ i, c.baseAction i = if i = 0 then 1 else 0)
    (p : RankOneHPair (d + 1)) (hp : (c.coeff p.val).1 0 = 0) :
    (c.coeff p.val).2 1 = noncentralCyclicStrictBit c p := by
  let i := p.val.val.1
  let j := p.val.val.2
  have hij : i < j := p.property.1
  have hi' : (0 : Fin (d + 1)) < i := p.property.2
  have hj' := hi'.trans hij
  have hi := ne_of_gt hi'
  have hj := ne_of_gt hj'
  let q : Idx (d + 1) := ⟨(0, j), hj'.le⟩
  let s : Idx (d + 1) := ⟨(0, i), hi'.le⟩
  let A := ∑ l, (c.coeff p.val).1 l * c.action 0 l 0
  let B := ∑ l, (c.coeff q).1 l * c.action i l 0
  let D := ∑ l, (c.coeff s).1 l * c.action j l 0
  let b := (c.coeff p.val).2 1
  have h₁ : ⁅T.x 0, ⁅T.x i, T.x j⁆⁆ = T.z 0 ^ (A + b).val := by
    have he := chart_nested_commutator_eq T hR hy hz 0 p.val hij (fun l hl => by
      have hn : l ≠ 0 := fun h => hl (h.symm ▸ hp)
      simp [ha, hn])
    simpa [hb, A, b] using he
  have h₂ : ⁅T.x i, ⁅T.x 0, T.x j⁆⁆ = T.z 0 ^ B.val := by
    have he := chart_nested_commutator_eq T hR hy hz i q hj' (fun l _ => by simp [ha, hi])
    simpa only [hb, ite_eq_right hi, mul_zero, add_zero] using he
  have h₃ : ⁅T.x j, ⁅T.x 0, T.x i⁆⁆ = T.z 0 ^ D.val := by
    have he := chart_nested_commutator_eq T hR hy hz j s hi' (fun l _ => by simp [ha, hj])
    simpa only [hb, ite_eq_right hj, mul_zero, add_zero] using he
  have h₂' : ⁅T.x i, ⁅T.x j, T.x 0⁆⁆ = T.z 0 ^ B.val := by
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let f := commutatorOnAbelianSecond (T.x i) hR
    let u : R := ⟨⁅T.x 0, T.x j⁆, mem_sup_left (commutator_mem_commutator (mem_top _) (mem_top _))⟩
    rw [show ⁅T.x j, T.x 0⁆ = (⁅T.x 0, T.x j⁆)⁻¹ from (commutatorElement_inv _ _).symm]
    change f u⁻¹ = _
    rw [map_inv, show f u = _ from h₂, involution_binaryPow_inv T.z0_square]
  have hJ := thirdLayer_commutator_jacobi_of_abelian_second hR (T.x 0) (T.x i) (T.x j)
  rw [h₁, h₂', h₃, ← binary_pow_add T.z0_square, ← binary_pow_add T.z0_square] at hJ
  have hzero : A + b + B + D = 0 := binaryPow_injective hz0 (hJ.trans (pow_zero _).symm)
  have hzero' : b + (A + B + D) = 0 := (show b + (A + B + D) = A + b + B + D by ac_rfl).trans hzero
  exact (eq_neg_of_add_eq_zero_left hzero').trans (ZMod.neg_eq_self_mod_two _)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.noncentralCyclicStrictBit_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.noncentralCyclicStrictBit_of_chart
