module

public import Erdos1160.HigmanNoncentralThirdLayerEightAbelianRelators
public import Erdos1160.HigmanNoncentralThirdLayerEightFullActionCount
public import Erdos1160.HigmanNoncentralThirdLayerFourProjection

import all Erdos1160.HigmanNoncentralThirdLayerEightAbelianReconstruction
import Erdos1160.NoncentralThirdLayerFullActionJacobi
import Erdos1160.ThirdLayerWordLifts

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement BigOperators

namespace Erdos1160.Higman

open CyclicChartAttachment

/-- The lower alternating form determines the Jacobi correction from
the lower coordinates of two upper relators. -/
def eightStrictCorrection {d k : ℕ} (r : ℕ) (c : NoncentralEightRelatorData d k)
    (q t : Idx d) : ZMod 2 :=
  ∑ l : Fin k, ∑ m : Fin k, (c.coeff q).1 l * (c.coeff t).1 m * binaryAlternatingEntry r l.val m.val

/-- The outside Jacobi relation recovers the first projected bottom bit
on a strict pair inside the third-layer centralizer. -/
noncomputable def rankTwoEightStrictBit {d k : ℕ} (c : NoncentralEightRelatorData d k)
    (p : FullActionEightStrictPair d) : ZMod 2 :=
  let i := p.val.val.1
  let j := p.val.val.2
  let hd : 2 ≤ d := p.property.2.trans i.isLt.le
  let x := fullActionEightOutside hd (0 : Fin 2)
  let q : Idx d := ⟨(x, i), (fullActionEightOutside_lt hd 0 p.property.2).le⟩
  let t : Idx d := ⟨(x, j), ((fullActionEightOutside_lt hd 0 p.property.2).trans p.property.1).le⟩
  let m (b : Fin 3) := eightMixedExponent c x p.val b + eightMixedExponent c j q b + eightMixedExponent c i t b
  ((m 0 + (c.baseSquare 0).val * (m 1 / 2) + (c.baseSquare 1).val * (m 2 / 2) : ℕ) : ZMod 2) +
    eightStrictCorrection 1 c t q

private def eightMixedHom {G : Type*} [Group G] (hL : Nat.card (FourthLayer G) = 2) (x : G) :
    SecondLayer G →* ThirdLayer G where
  toFun r := mixedCommutator x r
  map_one' := Subtype.ext (commutatorElement_one_right x)
  map_mul' r t := by
    apply Subtype.ext
    change ⁅x, (r : G) * t⁆ = ⁅x, (r : G)⁆ * ⁅x, (t : G)⁆
    rw [commutatorElement_mul_right_eq_mul_conj]
    have he : (r : G) * ⁅x, (t : G)⁆ = ⁅x, (t : G)⁆ * r :=
      (secondLayer_commute_thirdLayer_of_fourthLayer_card_two hL r (mixedCommutator x t)).eq
    rw [mul_assoc ⁅x, (r : G)⁆ (r : G), he]
    simp only [mul_assoc, mul_inv_cancel, mul_one]

set_option maxHeartbeats 500000 in
private theorem eightNestedExponent_thirdLayer {G : Type*} [Group G] {d k : ℕ}
    {c : NoncentralEightRelatorData d k} (T : NoncentralEightChart c G)
    (hL : Nat.card (FourthLayer G) = 2)
    (hy : ∀ j, T.y j ∈ SecondLayer G) (hz : ∀ j, T.z j ∈ ThirdLayer G)
    (i : Fin d) (p : Idx d) (hp : p.val.1 < p.val.2) :
    mixedCommutator (T.x i) (secondCommutator (T.x p.val.2) (T.x p.val.1)) =
      eightPowers (fun j => (⟨T.z j, hz j⟩ : ThirdLayer G)) (eightNestedExponent c i p) := by
  let R := SecondLayer G
  let K := ThirdLayer G
  let Z (b : Fin 3) : K := ⟨T.z b, hz b⟩
  let ZR (b : Fin 3) : R := ⟨T.z b, exponentTwoLayer_le R (hz b)⟩
  let Y (j : Fin k) : R := ⟨T.y j, hy j⟩
  let u := (c.coeff p).1
  let v := (c.coeff p).2
  let f := eightMixedHom hL (T.x i)
  let : CommGroup K := { (inferInstance : Group K) with
    mul_comm := fun a b => Subtype.ext
      (secondLayer_commute_thirdLayer_of_fourthLayer_card_two hL ⟨(a : G), exponentTwoLayer_le R a.property⟩ b).eq }
  have hupper : secondCommutator (T.x p.val.2) (T.x p.val.1) = bitWord Y u * bitWord ZR v := by
    apply Subtype.ext
    change ⁅T.x p.val.2, T.x p.val.1⁆ = R.subtype (bitWord Y u * bitWord ZR v)
    rw [map_mul, map_bitWord_hom, map_bitWord_hom]
    exact T.upper_comm p hp
  change f (secondCommutator (T.x p.val.2) (T.x p.val.1)) = eightPowers Z _
  rw [hupper, map_mul, map_bitWord_hom, map_bitWord_hom]
  have hY (j : Fin k) : (f ∘ Y) j = eightPowers Z (fun b => (c.action i j b).val) := by
    rw [← eightPowers_bitWord]
    apply Subtype.ext
    change ⁅T.x i, T.y j⁆ = K.subtype (bitWord Z (c.action i j))
    rw [map_bitWord_hom]
    exact T.action_eq i j
  have hYword : bitWord (f ∘ Y) u = eightPowers Z (eightMixedExponent c i p) := by
    rw [funext hY]
    exact eightPowers_collect Z (fun j b => (c.action i j b).val) u
  have hZ0 : f (ZR 0) = 1 := by
    apply Subtype.ext
    have h : Commute (T.x i) (T.z 0) := mem_center_iff.mp T.central_z0 (T.x i)
    exact h.commutator_eq
  have hZ (b : Fin 2) : f (ZR b.succ) = Z 0 ^ (c.baseAction i b).val :=
    Subtype.ext (T.base_action_eq i b)
  let m := ∑ b : Fin 2, (v b.succ).val * (c.baseAction i b).val
  have hZword : bitWord (f ∘ ZR) v = eightPowers Z (Fin.cons m 0) := by
    have hZ₁ : f (ZR 1) = Z 0 ^ (c.baseAction i 0).val := hZ 0
    have hZ₂ : f (ZR 2) = Z 0 ^ (c.baseAction i 1).val := hZ 1
    rw [eightPowers_bitWord]
    change f (ZR 0) ^ (v 0).val * f (ZR 1) ^ (v 1).val * f (ZR 2) ^ (v 2).val =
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

private theorem eightNestedExponent_centralizer {d k : ℕ} {c : NoncentralEightRelatorData d k}
    (hbase : ∀ (i : Fin d) (b : Fin 2), c.baseAction i b = if i.val = b.val then 1 else 0)
    {i : Fin d} (hi : 2 ≤ i.val) (p : Idx d) :
    eightNestedExponent c i p = fun b => eightMixedExponent c i p b := by
  have hb (b : Fin 2) : c.baseAction i b = 0 := by
    rw [hbase, ite_eq_right (Nat.ne_of_gt (b.isLt.trans_le hi))]
  funext b
  refine Fin.cases ?_ (fun _ => rfl) b
  simp [eightNestedExponent, hb]

set_option maxHeartbeats 800000 in
/-- The corrected Jacobi identity recovers one bottom coordinate of a
strict inner relator in the rank-two chart. -/
theorem rankTwoEightStrictBit_of_chart {G : Type*} [Group G] {d k : ℕ}
    {c : NoncentralEightRelatorData d k} (T : NoncentralEightChart c G)
    (hL : Nat.card (FourthLayer G) = 2)
    (hy : ∀ j, T.y j ∈ SecondLayer G) (hz : ∀ j, T.z j ∈ ThirdLayer G)
    (hzinj : Function.Injective (bitWord T.z))
    (hcentralizer : ∀ i : Fin d, 2 ≤ i.val → ∀ z ∈ ThirdLayer G, Commute (T.x i) z)
    (hbase : ∀ (i : Fin d) (b : Fin 2), c.baseAction i b = if i.val = b.val then 1 else 0)
    (hcomm : ∀ (q t : Idx d), q.val.1 < q.val.2 → t.val.1 < t.val.2 →
      ⁅⁅T.x q.val.1, T.x q.val.2⁆, ⁅T.x t.val.1, T.x t.val.2⁆⁆ =
        T.z 0 ^ (eightStrictCorrection 1 c q t).val)
    (p : FullActionEightStrictPair d) : (c.coeff p.val).2 1 = rankTwoEightStrictBit c p := by
  let R := SecondLayer G
  let K := ThirdLayer G
  let Z (b : Fin 3) : K := ⟨T.z b, hz b⟩
  let : CommGroup K := { (inferInstance : Group K) with
    mul_comm := fun a b => Subtype.ext
      (secondLayer_commute_thirdLayer_of_fourthLayer_card_two hL ⟨(a : G), exponentTwoLayer_le R a.property⟩ b).eq }
  let i := p.val.val.1
  let j := p.val.val.2
  let hd : 2 ≤ d := p.property.2.trans i.isLt.le
  let x := fullActionEightOutside hd (0 : Fin 2)
  have hi : 2 ≤ i.val := p.property.2
  have hij : i < j := p.property.1
  have hxI : x < i := fullActionEightOutside_lt hd 0 hi
  have hxJ : x < j := hxI.trans hij
  have hj : 2 ≤ j.val := hi.trans (Nat.le_of_lt hij)
  let q : Idx d := ⟨(x, i), hxI.le⟩
  let t : Idx d := ⟨(x, j), hxJ.le⟩
  let m (b : Fin 3) := eightMixedExponent c x p.val b + eightMixedExponent c j q b + eightMixedExponent c i t b
  let corr := eightStrictCorrection 1 c t q
  let v := eightNestedExponent c x p.val + (fun b => eightMixedExponent c j q b) +
    (fun b => eightMixedExponent c i t b)
  have h₀ : Z 0 ^ 2 = 1 := Subtype.ext T.z0_square
  have hsq (b : Fin 2) : Z b.succ ^ 2 = Z 0 ^ (c.baseSquare b).val := Subtype.ext (T.third_square b)
  have h₁ := eightNestedExponent_thirdLayer T hL hy hz x p.val hij
  have h₂ := eightNestedExponent_thirdLayer T hL hy hz j q hxI
  have h₃ := eightNestedExponent_thirdLayer T hL hy hz i t hxJ
  rw [eightNestedExponent_centralizer hbase hj q] at h₂
  rw [eightNestedExponent_centralizer hbase hi t] at h₃
  let f := eightMixedHom hL (T.x i)
  have hInv : secondCommutator (T.x x) (T.x j) = (secondCommutator (T.x j) (T.x x))⁻¹ :=
    Subtype.ext (commutatorElement_inv _ _).symm
  have hinv₃ : (f (secondCommutator (T.x j) (T.x x)))⁻¹ = f (secondCommutator (T.x j) (T.x x)) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_two]
    apply Subtype.ext
    exact mixed_commutator_sq_eq_one_of_centralizes_nextLayer (secondCommutator (T.x j) (T.x x)) (T.x i)
      (fun z hz => secondLayer_commute_thirdLayer_of_fourthLayer_card_two hL _ ⟨z, hz⟩) (hcentralizer i hi)
  have h₃' : mixedCommutator (T.x i) (secondCommutator (T.x x) (T.x j)) =
      eightPowers Z (fun b => eightMixedExponent c i t b) := by
    change f (secondCommutator (T.x x) (T.x j)) = _
    rw [hInv, map_inv, hinv₃]
    exact h₃
  have hJ : mixedCommutator (T.x x) (secondCommutator (T.x j) (T.x i)) *
      mixedCommutator (T.x j) (secondCommutator (T.x i) (T.x x)) *
      mixedCommutator (T.x i) (secondCommutator (T.x x) (T.x j)) = Z 0 ^ corr.val := by
    apply Subtype.ext
    change ⁅T.x x, ⁅T.x j, T.x i⁆⁆ * ⁅T.x j, ⁅T.x i, T.x x⁆⁆ * ⁅T.x i, ⁅T.x x, T.x j⁆⁆ =
      T.z 0 ^ corr.val
    rw [full_thirdLayer_action_jacobi_with_commutator hL _ _ _ (hcentralizer j hj) (hcentralizer i hi)]
    exact hcomm t q hxJ hxI
  rw [h₁, h₂, h₃', eightPowers_mul, eightPowers_mul, eightPowers_normal Z c.baseSquare h₀ hsq] at hJ
  have hCorrWord : bitWord Z (Fin.cons corr 0) = Z 0 ^ corr.val := by
    change bitWord (Z ∘ Fin.succ) 0 * Z 0 ^ corr.val = _
    rw [bitWord_zero, one_mul]
  have hV : eightBinaryNormal c.baseSquare v = Fin.cons corr 0 := by
    apply hzinj
    have he := congrArg K.subtype (hJ.trans hCorrWord.symm)
    rw [map_bitWord_hom, map_bitWord_hom] at he
    exact he
  have houter : (∑ b : Fin 2, ((c.coeff p.val).2 b.succ).val * (c.baseAction x b).val) =
      ((c.coeff p.val).2 1).val := by
    rw [Finset.sum_eq_single (0 : Fin 2)]
    · rw [hbase, show x.val = 0 from rfl, Fin.val_zero, ite_eq_left rfl,
        show (1 : ZMod 2).val = 1 by decide, Nat.mul_one]
      rfl
    · intro b _ hb
      have hne : x.val ≠ b.val := fun h => hb (Fin.ext h.symm)
      simp [hbase, hne]
    · simp
  have hv₀ : v 0 = ((c.coeff p.val).2 1).val + m 0 := by
    change eightMixedExponent c x p.val 0 +
      (∑ b : Fin 2, ((c.coeff p.val).2 b.succ).val * (c.baseAction x b).val) +
      eightMixedExponent c j q 0 + eightMixedExponent c i t 0 = _
    rw [houter]
    unfold m
    ac_rfl
  have hv₁ : v 1 = m 1 := rfl
  have hv₂ : v 2 = m 2 := rfl
  have hbit := congrFun hV 0
  change ((v 0 + (c.baseSquare 0).val * (v 1 / 2) + (c.baseSquare 1).val * (v 2 / 2) : ℕ) : ZMod 2) = corr at hbit
  rw [hv₀, hv₁, hv₂] at hbit
  have hbit' : (c.coeff p.val).2 1 +
      ((m 0 + (c.baseSquare 0).val * (m 1 / 2) + (c.baseSquare 1).val * (m 2 / 2) : ℕ) : ZMod 2) = corr := by
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val] at hbit ⊢
    simpa only [add_assoc] using hbit
  change (c.coeff p.val).2 1 = _ + corr
  rw [eq_sub_of_add_eq hbit', sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.rankTwoEightStrictBit_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.rankTwoEightStrictBit_of_chart
