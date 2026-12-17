module

public import Erdos1160.HigmanNoncentralThirdLayerEightAbelianRelators

public import Erdos1160.HigmanCyclicChartAttachmentBasics
import Erdos1160.NoncentralCyclicThirdLayer
import Erdos1160.ThirdLayerWordLifts
import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement BigOperators

namespace Erdos1160.Higman

open CyclicChartAttachment

private def eightPowers {A : Type*} [Group A] (z : Fin 3 → A) (v : Fin 3 → ℕ) : A :=
  z 0 ^ v 0 * z 1 ^ v 1 * z 2 ^ v 2

private theorem eightPowers_mul {A : Type*} [CommGroup A] (z : Fin 3 → A) (u v : Fin 3 → ℕ) :
    eightPowers z u * eightPowers z v = eightPowers z (u + v) := by
  simp only [eightPowers, Pi.add_apply, pow_add]
  ac_rfl

private theorem eightPowers_pow {A : Type*} [CommGroup A] (z : Fin 3 → A) (u : Fin 3 → ℕ) (k : ℕ) :
    eightPowers z u ^ k = eightPowers z (fun b => k * u b) := by
  simp only [eightPowers, mul_pow, pow_mul']

private theorem eightPowers_bitWord {A : Type*} [CommGroup A] (z : Fin 3 → A) (v : Fin 3 → ZMod 2) :
    bitWord z v = eightPowers z (fun i => (v i).val) := by
  change (1 * z 2 ^ (v 2).val) * z 1 ^ (v 1).val * z 0 ^ (v 0).val = _
  rw [one_mul, eightPowers]
  ac_rfl

private theorem eightPowers_collect {A : Type*} [CommGroup A] (z : Fin 3 → A) {k : ℕ}
    (v : Fin k → Fin 3 → ℕ) (u : Fin k → ZMod 2) :
    bitWord (fun j => eightPowers z (v j)) u =
      eightPowers z (fun b => ∑ j, (u j).val * v j b) := by
  induction k with
  | zero => simp [bitWord, eightPowers]
  | succ k ih =>
    rw [bitWord]
    change bitWord (fun j : Fin k => eightPowers z (v j.succ)) (Fin.tail u) *
      eightPowers z (v 0) ^ (u 0).val = _
    rw [ih, eightPowers_pow, eightPowers_mul]
    congr 1
    funext b
    rw [Fin.sum_univ_succ, Pi.add_apply]
    change (∑ j : Fin k, (u j.succ).val * v j.succ b) + (u 0).val * v 0 b =
      (u 0).val * v 0 b + ∑ j : Fin k, (u j.succ).val * v j.succ b
    exact Nat.add_comm _ _

private theorem power_split_two {A : Type*} [Group A] {z l : A} {s : ℕ}
    (hz : z ^ 2 = l ^ s) (m : ℕ) : z ^ m = z ^ (m % 2) * l ^ (s * (m / 2)) := by
  calc
    _ = z ^ (m % 2 + 2 * (m / 2)) := congrArg (fun j : ℕ => z ^ j) (Nat.mod_add_div m 2).symm
    _ = _ := by rw [pow_add, pow_mul z, hz, ← pow_mul]

private def eightBinaryNormal (s : Fin 2 → ZMod 2) (u : Fin 3 → ℕ) : Fin 3 → ZMod 2 :=
  Fin.cons (((u 0 + (s 0).val * (u 1 / 2) + (s 1).val * (u 2 / 2) : ℕ) : ZMod 2))
    (fun b : Fin 2 => (u b.succ : ZMod 2))

private theorem eightPowers_normal {A : Type*} [CommGroup A] (z : Fin 3 → A) (s : Fin 2 → ZMod 2)
    (h₀ : z 0 ^ 2 = 1) (hs : ∀ b : Fin 2, z b.succ ^ 2 = z 0 ^ (s b).val) (u : Fin 3 → ℕ) :
    eightPowers z u = bitWord z (eightBinaryNormal s u) := by
  simp only [eightPowers_bitWord, eightPowers]
  change z 0 ^ u 0 * z 1 ^ u 1 * z 2 ^ u 2 =
    z 0 ^ (((u 0 + (s 0).val * (u 1 / 2) + (s 1).val * (u 2 / 2) : ℕ) : ZMod 2).val) *
      z 1 ^ ((u 1 : ZMod 2).val) * z 2 ^ ((u 2 : ZMod 2).val)
  simp only [ZMod.val_natCast]
  have h₁ := power_split_two (hs 0) (u 1)
  have h₂ := power_split_two (hs 1) (u 2)
  change z 1 ^ u 1 = z 1 ^ (u 1 % 2) * z 0 ^ ((s 0).val * (u 1 / 2)) at h₁
  change z 2 ^ u 2 = z 2 ^ (u 2 % 2) * z 0 ^ ((s 1).val * (u 2 / 2)) at h₂
  rw [h₁, h₂, ← pow_eq_pow_mod _ h₀, pow_add, pow_add]
  ac_rfl

private def abelianSecondCommutator {G : Type*} [Group G] (x : G)
    (hR : ∀ r t : SecondLayer G, Commute (r : G) (t : G)) : SecondLayer G →* SecondLayer G where
  toFun r := secondCommutator x (r : G)
  map_one' := Subtype.ext (commutatorElement_one_right x)
  map_mul' r t := by
    apply Subtype.ext
    change ⁅x, (r : G) * t⁆ = ⁅x, (r : G)⁆ * ⁅x, (t : G)⁆
    rw [commutatorElement_mul_right_eq_mul_conj]
    have he : (r : G) * ⁅x, (t : G)⁆ = ⁅x, (t : G)⁆ * r :=
      (hR r (secondCommutator x t)).eq
    rw [mul_assoc ⁅x, (r : G)⁆ (r : G), he]
    simp only [mul_assoc, mul_inv_cancel, mul_one]

private def eightNestedExponent {d k : ℕ} (c : NoncentralEightRelatorData d k)
    (i : Fin d) (p : Idx d) : Fin 3 → ℕ :=
  Fin.cons (eightMixedExponent c i p 0 +
    ∑ b : Fin 2, ((c.coeff p).2 b.succ).val * (c.baseAction i b).val)
    (fun b : Fin 2 => eightMixedExponent c i p b.succ)

set_option maxHeartbeats 400000 in
private theorem eightNestedExponent_eq {G : Type*} [Group G] {d k : ℕ}
    {c : NoncentralEightRelatorData d k} (T : NoncentralEightChart c G)
    (hR : ∀ r t : SecondLayer G, Commute (r : G) (t : G))
    (hy : ∀ j, T.y j ∈ SecondLayer G) (hz : ∀ j, T.z j ∈ SecondLayer G)
    (i : Fin d) (p : Idx d) (hp : p.val.1 < p.val.2) :
    secondCommutator (T.x i) ⁅T.x p.val.2, T.x p.val.1⁆ =
      eightPowers (fun j => (⟨T.z j, hz j⟩ : SecondLayer G)) (eightNestedExponent c i p) := by
  let R := SecondLayer G
  let : CommGroup R := { (inferInstance : Group R) with
    mul_comm := fun a b => Subtype.ext (hR a b).eq }
  let Z (b : Fin 3) : R := ⟨T.z b, hz b⟩
  let Y (j : Fin k) : R := ⟨T.y j, hy j⟩
  let u := (c.coeff p).1
  let v := (c.coeff p).2
  let f := abelianSecondCommutator (T.x i) hR
  have hupper : secondCommutator (T.x p.val.2) (T.x p.val.1) = bitWord Y u * bitWord Z v := by
    apply Subtype.ext
    change ⁅T.x p.val.2, T.x p.val.1⁆ = R.subtype (bitWord Y u * bitWord Z v)
    rw [map_mul, map_bitWord_hom, map_bitWord_hom]
    exact T.upper_comm p hp
  change f (secondCommutator (T.x p.val.2) (T.x p.val.1)) = eightPowers Z _
  rw [hupper, map_mul, map_bitWord_hom, map_bitWord_hom]
  have hY (j : Fin k) : (f ∘ Y) j = eightPowers Z (fun b => (c.action i j b).val) := by
    rw [← eightPowers_bitWord]
    apply Subtype.ext
    change ⁅T.x i, T.y j⁆ = R.subtype (bitWord Z (c.action i j))
    rw [map_bitWord_hom]
    exact T.action_eq i j
  have hYword : bitWord (f ∘ Y) u = eightPowers Z (eightMixedExponent c i p) := by
    have hfy : f ∘ Y = fun j => eightPowers Z (fun b => (c.action i j b).val) := funext hY
    rw [hfy]
    exact eightPowers_collect Z (fun j b => (c.action i j b).val) u
  have hZ0 : f (Z 0) = 1 := by
    apply Subtype.ext
    have h : Commute (T.x i) (T.z 0) := mem_center_iff.mp T.central_z0 (T.x i)
    exact h.commutator_eq
  have hZ (b : Fin 2) : f (Z b.succ) = Z 0 ^ (c.baseAction i b).val :=
    Subtype.ext (T.base_action_eq i b)
  let m := ∑ b : Fin 2, (v b.succ).val * (c.baseAction i b).val
  have hZword : bitWord (f ∘ Z) v = eightPowers Z (Fin.cons m 0) := by
    have hZ₁ : f (Z 1) = Z 0 ^ (c.baseAction i 0).val := hZ 0
    have hZ₂ : f (Z 2) = Z 0 ^ (c.baseAction i 1).val := hZ 1
    rw [eightPowers_bitWord]
    change f (Z 0) ^ (v 0).val * f (Z 1) ^ (v 1).val * f (Z 2) ^ (v 2).val =
      Z 0 ^ m * Z 1 ^ 0 * Z 2 ^ 0
    rw [hZ0, hZ₁, hZ₂, one_pow, one_mul, pow_zero, pow_zero, mul_one, mul_one,
      ← pow_mul, ← pow_mul, ← pow_add]
    congr 1
    simp only [m, Fin.sum_univ_two]
    change (c.baseAction i 0).val * (v 1).val + (c.baseAction i 1).val * (v 2).val =
      (v 1).val * (c.baseAction i 0).val + (v 2).val * (c.baseAction i 1).val
    ac_rfl
  rw [hYword, hZword, eightPowers_mul]
  congr 1
  funext b
  refine Fin.cases rfl (fun b => ?_) b
  change eightMixedExponent c i p b.succ + 0 = eightMixedExponent c i p b.succ
  exact Nat.add_zero _

private theorem eightNestedExponent_inside {d k : ℕ} {c : NoncentralEightRelatorData d k}
    (hinner : ∀ i : Fin d, 2 ≤ i.val → ∀ (j : Fin k) (b : Fin 2), c.action i j b.succ = 0)
    (hbase : ∀ (i : Fin d) (b : Fin 2), c.baseAction i b = if i.val = b.val then 1 else 0)
    {i : Fin d} (hi : 2 ≤ i.val) (p : Idx d) :
    eightNestedExponent c i p = Fin.cons (eightMixedExponent c i p 0) 0 := by
  have hb (b : Fin 2) : c.baseAction i b = 0 := by
    rw [hbase, ite_eq_right (Nat.ne_of_gt (b.isLt.trans_le hi))]
  funext b
  refine Fin.cases ?_ (fun b => ?_) b
  · simp [eightNestedExponent, hb]
  · simp [eightNestedExponent, eightMixedExponent, hinner i hi]

set_option maxHeartbeats 600000 in
/-- On each strict pair in the conjugation kernel, the two outside Jacobi
identities recover the two noncentral bottom coefficients. -/
theorem noncentralEightStrictBit_of_chart {G : Type*} [Group G] {d k : ℕ}
    {c : NoncentralEightRelatorData d k} (T : NoncentralEightChart c G)
    (hR : ∀ r t : SecondLayer G, Commute (r : G) (t : G))
    (hy : ∀ j, T.y j ∈ SecondLayer G) (hz : ∀ j, T.z j ∈ SecondLayer G)
    (hzinj : Function.Injective (bitWord T.z))
    (hinner : ∀ i : Fin d, 2 ≤ i.val → ∀ (j : Fin k) (b : Fin 2), c.action i j b.succ = 0)
    (hbase : ∀ (i : Fin d) (b : Fin 2), c.baseAction i b = if i.val = b.val then 1 else 0)
    (p : FullActionEightStrictPair d) (a : Fin 2) :
    (c.coeff p.val).2 a.succ = noncentralEightStrictBit c p a := by
  let R := SecondLayer G
  let : CommGroup R := { (inferInstance : Group R) with
    mul_comm := fun a b => Subtype.ext (hR a b).eq }
  let Z (b : Fin 3) : R := ⟨T.z b, hz b⟩
  let i := p.val.val.1
  let j := p.val.val.2
  let hd : 2 ≤ d := p.property.2.trans p.val.val.1.isLt.le
  let x : Fin d := fullActionEightOutside hd a
  have hi : 2 ≤ i.val := p.property.2
  have hij : i < j := p.property.1
  have hxI : x < i := fullActionEightOutside_lt hd a hi
  have hxJ : x < j := hxI.trans hij
  have hj : 2 ≤ j.val := hi.trans (Nat.le_of_lt hij)
  let q : Idx d := ⟨(x, i), hxI.le⟩
  let s : Idx d := ⟨(x, j), hxJ.le⟩
  have h₀ : Z 0 ^ 2 = 1 := Subtype.ext T.z0_square
  have hsq (b : Fin 2) : Z b.succ ^ 2 = Z 0 ^ (c.baseSquare b).val :=
    Subtype.ext (T.third_square b)
  have h₁ := eightNestedExponent_eq T hR hy hz x p.val hij
  have h₂ := eightNestedExponent_eq T hR hy hz j q hxI
  have h₃ := eightNestedExponent_eq T hR hy hz i s hxJ
  rw [eightNestedExponent_inside hinner hbase hj q] at h₂
  rw [eightNestedExponent_inside hinner hbase hi s] at h₃
  change secondCommutator (T.x i) ⁅T.x j, T.x x⁆ = Z 0 ^ eightMixedExponent c i s 0 *
    Z 1 ^ 0 * Z 2 ^ 0 at h₃
  rw [pow_zero, pow_zero, mul_one, mul_one] at h₃
  have h₃' : secondCommutator (T.x i) ⁅T.x x, T.x j⁆ = Z 0 ^ eightMixedExponent c i s 0 := by
    let f := abelianSecondCommutator (T.x i) hR
    have hh : secondCommutator (T.x x) (T.x j) = (secondCommutator (T.x j) (T.x x))⁻¹ :=
      Subtype.ext (commutatorElement_inv _ _).symm
    change f (secondCommutator (T.x x) (T.x j)) = _
    rw [hh, map_inv, show f (secondCommutator (T.x j) (T.x x)) = _ from h₃]
    rw [← inv_pow, show (Z 0)⁻¹ = Z 0 from
      inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using h₀)]
  let w : Fin 3 → ℕ := Fin.cons (eightMixedExponent c i s 0) 0
  have h₃'' : secondCommutator (T.x i) ⁅T.x x, T.x j⁆ = eightPowers Z w := by
    change secondCommutator (T.x i) ⁅T.x x, T.x j⁆ = Z 0 ^ eightMixedExponent c i s 0 *
      Z 1 ^ 0 * Z 2 ^ 0
    rw [pow_zero, pow_zero, mul_one, mul_one]
    exact h₃'
  have hJ : secondCommutator (T.x x) ⁅T.x j, T.x i⁆ *
      secondCommutator (T.x j) ⁅T.x i, T.x x⁆ * secondCommutator (T.x i) ⁅T.x x, T.x j⁆ = 1 :=
    Subtype.ext (thirdLayer_commutator_jacobi_of_abelian_second hR (T.x x) (T.x j) (T.x i))
  rw [h₁, h₂, h₃'', eightPowers_mul, eightPowers_mul, eightPowers_normal Z c.baseSquare h₀ hsq] at hJ
  let v := eightNestedExponent c x p.val + Fin.cons (eightMixedExponent c j q 0) 0 + w
  have hzJ : bitWord Z (eightBinaryNormal c.baseSquare v) = bitWord Z 0 := by
    rw [bitWord_zero]
    exact hJ
  have hvJ : eightBinaryNormal c.baseSquare v = 0 := by
    apply hzinj
    have h := congrArg R.subtype hzJ
    rw [map_bitWord_hom, map_bitWord_hom] at h
    exact h
  have houter : (∑ b : Fin 2, ((c.coeff p.val).2 b.succ).val * (c.baseAction x b).val) =
      ((c.coeff p.val).2 a.succ).val := by
    rw [Finset.sum_eq_single a]
    · rw [hbase, show x.val = a.val from rfl, ite_eq_left rfl,
        show (1 : ZMod 2).val = 1 by decide, Nat.mul_one]
    · intro b _ hb
      have hne : x.val ≠ b.val := fun h => hb (Fin.ext h.symm)
      simp [hbase, hne]
    · simp
  have hv₀ : v 0 = eightMixedExponent c x p.val 0 + ((c.coeff p.val).2 a.succ).val +
      eightMixedExponent c j q 0 + eightMixedExponent c i s 0 := by
    change eightMixedExponent c x p.val 0 +
      (∑ b : Fin 2, ((c.coeff p.val).2 b.succ).val * (c.baseAction x b).val) +
      eightMixedExponent c j q 0 + eightMixedExponent c i s 0 = _
    rw [houter]
  have hv₁ : v 1 = eightMixedExponent c x p.val 1 := by
    change eightMixedExponent c x p.val 1 + 0 + 0 = _
    simp
  have hv₂ : v 2 = eightMixedExponent c x p.val 2 := by
    change eightMixedExponent c x p.val 2 + 0 + 0 = _
    simp
  have hbit := congrFun hvJ 0
  change ((v 0 + (c.baseSquare 0).val * (v 1 / 2) + (c.baseSquare 1).val * (v 2 / 2) : ℕ) :
    ZMod 2) = 0 at hbit
  rw [hv₀, hv₁, hv₂] at hbit
  have hbit' : (c.coeff p.val).2 a.succ + noncentralEightStrictBit c p a = 0 := by
    change (c.coeff p.val).2 a.succ +
      ((eightMixedExponent c x p.val 0 + eightMixedExponent c j q 0 +
        eightMixedExponent c i s 0 + (c.baseSquare 0).val * (eightMixedExponent c x p.val 1 / 2) +
        (c.baseSquare 1).val * (eightMixedExponent c x p.val 2 / 2) : ℕ) : ZMod 2) = 0
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at hbit ⊢
    convert hbit using 1
    ac_rfl
  exact (eq_neg_of_add_eq_zero_left hbit').trans (ZMod.neg_eq_self_mod_two _)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.noncentralEightStrictBit_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.noncentralEightStrictBit_of_chart
