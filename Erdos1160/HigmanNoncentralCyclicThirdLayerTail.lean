module

public import Erdos1160.HigmanNoncentralCyclicStrictAttachment
public import Erdos1160.HigmanNoncentralCyclicThirdLayerEffective
public import Erdos1160.HigmanNoncentralThirdLayerFourAttachment
public import Erdos1160.HigmanNoncentralThirdLayerFourBasis
public import Erdos1160.HigmanBinaryHyperplaneDiagonal
public import Erdos1160.ThirdLayerResidualPairing

import Erdos1160.HigmanCentralThirdLayerFourIntrinsic

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

open CyclicChartAttachment

/-- The third exponent-two layer is cyclic of order four and noncentral. -/
def HasNoncentralCyclicThirdLayerOrderFour (G : FiniteGrp.{0}) : Prop :=
  Nat.card (ThirdLayer G) = 4 ∧ ¬ ThirdLayer G ≤ center G ∧ IsCyclic (ThirdLayer G)

private theorem two_le_rank_of_noncentral_thirdLayer {G : FiniteGrp.{0}}
    (h : ¬ ThirdLayer G ≤ center G) : 2 ≤ Group.rank G := by
  by_contra! hr
  obtain ⟨S, hS, hgen⟩ := Group.rank_spec G
  obtain ⟨a, ha⟩ := Finset.card_le_one_iff_subset_singleton.mp (hS.trans_le (by omega))
  have hz : zpowers a = ⊤ := by
    apply top_unique
    rw [← hgen, closure_le]
    intro y hy
    rw [Finset.mem_singleton.mp (ha hy)]
    exact mem_zpowers a
  let : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨a, hz⟩
  let : CommGroup G := IsCyclic.commGroup
  exact h (fun x _ => mem_center_iff.mpr (fun g => mul_comm g x))

private theorem binaryHom_eq_of_same_kernel {K : Type*} [Group K]
    (p q : K →* Multiplicative (ZMod 2)) (h : ∀ u, p u = 1 ↔ q u = 1) : p = q := by
  ext u
  apply Multiplicative.toAdd.injective
  rcases zmod_two_cases (p u).toAdd with hp | hp
  · exact hp.trans (congrArg Multiplicative.toAdd ((h u).mp (Multiplicative.toAdd.injective hp))).symm
  · rcases zmod_two_cases (q u).toAdd with hq | hq
    · exact (one_ne_zero (hp.symm.trans (congrArg Multiplicative.toAdd
        ((h u).mpr (Multiplicative.toAdd.injective hq))))).elim
    · exact hp.trans hq.symm

private theorem firstClass_action_zero_iff {G : Type*} [Group G]
    (C : NoncentralCyclicThirdLayer G) (x : G) : firstClass x ∈ C.actionLinear.ker ↔ C.action x = 1 := by
  rw [LinearMap.mem_ker]
  change (C.action x).toAdd = 0 ↔ C.action x = 1
  constructor
  · intro h
    exact Multiplicative.toAdd.injective (show (C.action x).toAdd = (1 : Multiplicative (ZMod 2)).toAdd from h)
  · intro h
    rw [h, toAdd_one]

private theorem full_rank_params {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (hK : Nat.card (ThirdLayer G) = 4)
    (hnc : ¬ ThirdLayer G ≤ center G) (C : NoncentralCyclicThirdLayer G) :
    ∃ d k : ℕ, d + 1 + (k + 1) + 2 = n ∧ 1 ≤ d ∧
      Module.finrank (ZMod 2) (FirstSpace G) = d + 1 ∧
      Module.finrank (ZMod 2) (SecondSpace G) = k + 1 := by
  let d := Group.rank G
  let k := n - d - 2
  have hKd : Nat.card (ThirdLayer G) = 2 ^ 2 := hK
  have hd := rank_add_two_le_of_thirdLayer hG hKd
  have hdk : (2 + k) + d = n := by dsimp [k]; omega
  have hG' : Nat.card G = 2 ^ ((2 + k) + d) := hG.trans (congrArg (2 ^ ·) hdk.symm)
  obtain ⟨hv, hw⟩ := thirdLayer_dimensions_of_order hG' (rfl : Group.rank G = d) hKd
  have hd₂ : 2 ≤ d := two_le_rank_of_noncentral_thirdLayer hnc
  let : Finite (SecondSpace G) := finite_exponentTwoLayerSpace (SecondLayer G)
  let : FiniteDimensional (ZMod 2) (SecondSpace G) := Module.Finite.of_finite
  have hk : 1 ≤ k := by
    by_contra! h
    have hm := C.tau.finrank_range_add_finrank_ker
    change Module.finrank (ZMod 2) C.tau.range + Module.finrank (ZMod 2) C.tau.ker =
      Module.finrank (ZMod 2) (SecondSpace G) at hm
    rw [hw] at hm
    exact C.tau_ne_zero (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp (by omega)))
  exact ⟨d - 1, k - 1, by omega, by omega, by rw [hv]; omega, by rw [hw]; omega⟩

private theorem involution_equiv_pow {G : Type*} [Group G] {L : Subgroup G}
    (hL : Nat.card L = 2) (e : L ≃* Multiplicative (ZMod 2)) (z : L) (hz : z ≠ 1)
    (b : ZMod 2) : e.symm (Multiplicative.ofAdd b) = z ^ b.val := by
  rcases zmod_two_cases b with rfl | rfl
  · exact (map_one e.symm).trans (pow_zero z).symm
  · obtain ⟨_, _, hu⟩ := (Nat.card_eq_two_iff' (1 : L)).mp hL
    have hne : e.symm (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by
      intro h
      exact one_ne_zero (Multiplicative.ofAdd.injective (e.symm.injective (h.trans e.symm.map_one.symm)))
    change e.symm (Multiplicative.ofAdd (1 : ZMod 2)) = z ^ 1
    rw [pow_one]
    exact (hu _ hne).trans (hu z hz).symm

set_option maxHeartbeats 4000000 in
/-- Every cyclic noncentral third layer of order four gives a counted chart. -/
theorem noncentralCyclicThirdLayerOrderFour_chart_cover {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasNoncentralCyclicThirdLayerOrderFour G) :
    ∃ d k r : ℕ, d + 1 + (k + 1) + 2 = n ∧ 1 ≤ d ∧ r ≤ d ∧
      HasNoncentralCyclicFourChart (d := d) (k := k) r G := by
  classical
  let R := SecondLayer G
  let K := ThirdLayer G
  let L := FourthLayer G
  let V := FirstSpace G
  let W := SecondSpace G
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace R
  let : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  let : FiniteDimensional (ZMod 2) W := Module.Finite.of_finite
  obtain ⟨hK, hnc, hcyc⟩ := h
  have hpG : IsPGroup 2 G := IsPGroup.of_card hG
  have hL : Nat.card L = 2 := exponentTwoLayer_card_two_of_noncentral_card_four hpG K hK hnc
  obtain ⟨p, _, _, hp, _, _, _, _, _⟩ := exists_noncentralFour_projected_relations hpG hK hnc
  obtain ⟨z, a, hz, hp0, hp1, hzc, hzn, hzs, hz1s, hLpow, ha, _, hza, haCent⟩ :=
    exists_noncentralFour_bottom_basis hpG hK hnc p hp
  have he : Nonempty (K ≃* Multiplicative (ZMod 4)) := by
    have h := (zmodCyclicMulEquiv hcyc).symm
    rw [hK] at h
    exact ⟨h⟩
  obtain ⟨e⟩ := he
  obtain ⟨C, _, hCa⟩ := NoncentralCyclicThirdLayer.exists_of_character e a ha haCent
  have hPL : C.parityKernel = L := C.parityKernel_eq_fourthLayer
  have hCp : C.parity = p := binaryHom_eq_of_same_kernel C.parity p (fun u => by
    rw [← C.mem_parityKernel_iff, hPL, hp])
  have hcent : L ≤ center G := normal_card_two_le_center L hL
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let eL : L ≃* Multiplicative (ZMod 2) := mulEquivOfPrimeCardEq hL (Nat.card_zmod 2)
  let z₀ : L := ⟨z 0, (hp _).mp hp0⟩
  have hz₀ : z₀ ≠ 1 := fun h => hzn (congrArg Subtype.val h)
  have hmix (u : R) (x : G) (hx : firstClass x ∈ C.actionLinear.ker) : ⁅(u : G), x⁆ ∈ L := by
    rw [← hPL]
    exact C.mixed_mem_parityKernel_of_action_eq_one u ((firstClass_action_zero_iff C x).mp hx)
  have hAb (u : K) (x : G) (hx : firstClass x ∈ C.actionLinear.ker) : Commute (u : G) x := by
    have hh := (firstClass_action_zero_iff C x).mp hx
    rw [hCa] at hh
    exact (haCent x).mp hh u
  obtain ⟨B, hB⟩ := exists_thirdLayer_residual_commutator_pairing hcent eL C.actionLinear C.commute_second hmix hAb
  let B₀ : C.actionLinear.ker →ₗ[ZMod 2] C.tau.ker →ₗ[ZMod 2] ZMod 2 :=
    LinearMap.mk₂ _ (fun x y => B y x)
      (fun x y u => map_add (B u) x y) (fun b x u => map_smul (B u) b x)
      (fun x u v => by
        change (B ((u : W) + (v : W))) x = _
        rw [map_add, LinearMap.add_apply])
      (fun b x u => by
        change (B (b • (u : W))) x = _
        rw [map_smul, LinearMap.smul_apply])
  obtain ⟨d, k, hdk, hd, hv, hw⟩ := full_rank_params hG hK hnc C
  obtain ⟨r, hrd, _, v, w, u, s, hv₀, hw₀, hvu, hws, hdiag⟩ :=
    exists_binary_hyperplane_diagonal_coordinates hv hw C.actionLinear C.tau C.actionLinear_ne_zero C.tau_ne_zero B₀
  obtain ⟨x, y, hx, hy⟩ := exists_noncentralFour_basis_lifts v w
  have hx0 (i : Fin (d + 1)) : (a (x i)).toAdd = if i = 0 then 1 else 0 := by
    rw [← hCa]
    change C.actionLinear (firstClass (x i)) = _
    rw [← hv₀, hx, Pi.single_apply]
    simp only [eq_comm]
  have hy0 (j : Fin (k + 1)) : (C.squareParity (y j)).toAdd = if j = 0 then 1 else 0 := by
    change C.tau (secondClass (y j)) = _
    rw [← hw₀, hy, Pi.single_apply]
    simp only [eq_comm]
  have hxl (i : Fin (d + 1)) (hi : i ≠ 0) : a (x i) = 1 :=
    Multiplicative.toAdd.injective (by rw [hx0, ite_eq_right hi]; rfl)
  obtain ⟨c, T, hTx, hTy, hTz, hcoeff, _, haction⟩ := exists_noncentralFourChart_of_lifts v w x y hx hy z hz p hp0 hp1
    hzc hzs hLpow hz1s (fun j => C.commute_second_third (y j) (z 1))
    (fun u t => (C.commute_second u t).commutator_eq.symm ▸ L.one_mem)
    (fun g => by
      rw [← commutatorElement_inv]
      exact L.inv_mem (mem_sup_left (commutator_mem_commutator (z 1).property (mem_top g))))
  have hhigh (i : Fin (d + 1)) (j : Fin (k + 1)) :
      c.action i j 1 = if i = 0 ∧ j = 0 then 1 else 0 := by
    rw [haction, ← hCp]
    have hrev : mixedCommutator (x i) (y j) =
        (⟨⁅(y j : G), x i⁆, mem_sup_left (commutator_mem_commutator (y j).property (mem_top (x i)))⟩ : K)⁻¹ :=
      Subtype.ext (commutatorElement_inv _ _).symm
    rw [hrev, map_inv, toAdd_inv, ZMod.neg_eq_self_mod_two, C.mixed_parity]
    change (C.action (x i)).toAdd * (C.squareParity (y j)).toAdd = _
    rw [hCa, hx0, hy0]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj]
  have hbase (i : Fin (d + 1)) : c.baseAction i = if i = 0 then 1 else 0 := by
    apply binaryPow_injective hzn
    have he := T.base_action_eq i
    rw [hTx, hTz] at he
    change ⁅x i, (z 1 : G)⁆ = (z 0 : G) ^ (c.baseAction i).val at he
    change (z 0 : G) ^ (c.baseAction i).val = (z 0 : G) ^ (if i = 0 then 1 else 0 : ZMod 2).val
    rw [← he, ← hx0, ← hza, show ⁅x i, (z 1 : G)⁆ = (⁅(z 1 : G), x i⁆)⁻¹ from
      (commutatorElement_inv _ _).symm, hza, involution_binaryPow_inv hzs]
  have hdim (i : Fin d) : firstClass (x i.succ) ∈ C.actionLinear.ker :=
    (firstClass_action_zero_iff C _).mpr (hCa.symm ▸ hxl i.succ (Fin.succ_ne_zero i))
  have hlow (i : Fin d) (j : Fin k) :
      c.action i.succ j.succ 0 = if i.val = j.val ∧ i.val < r then 1 else 0 := by
    have hu : (⟨firstClass (x i.succ), hdim i⟩ : C.actionLinear.ker) = u i :=
      Subtype.ext (v.injective ((hx _).trans (hvu i).symm))
    have hs : secondClass (y j.succ) = s j :=
      w.injective ((hy _).trans (hws j).symm)
    have he := hB (y j.succ) (x i.succ) (hdim i)
    change (eL.symm (Multiplicative.ofAdd (B (secondClass (y j.succ))
      ⟨firstClass (x i.succ), hdim i⟩)) : G) = ⁅(y j.succ : G), x i.succ⁆ at he
    rw [hs, hu, show B (s j) (u i) = B₀ (u i) (s j) from rfl, hdiag,
      involution_equiv_pow hL eL z₀ hz₀] at he
    have hcomm := T.action_eq i.succ j.succ
    rw [hTx, hTy, hTz, bitWord] at hcomm
    change ⁅x i.succ, (y j.succ : G)⁆ =
      (1 * (z 1 : G) ^ (c.action i.succ j.succ 1).val) * (z 0 : G) ^ (c.action i.succ j.succ 0).val at hcomm
    rw [hhigh, ite_eq_right (fun h => Fin.succ_ne_zero i h.1), ZMod.val_zero, pow_zero, one_mul, one_mul] at hcomm
    apply binaryPow_injective hzn
    change (z 0 : G) ^ (c.action i.succ j.succ 0).val =
      (z 0 : G) ^ (if i.val = j.val ∧ i.val < r then 1 else 0 : ZMod 2).val
    change (z 0 : G) ^ (if i.val = j.val ∧ i.val < r then 1 else 0 : ZMod 2).val =
      ⁅(y j.succ : G), x i.succ⁆ at he
    rw [← hcomm, show ⁅x i.succ, (y j.succ : G)⁆ = (⁅(y j.succ : G), x i.succ⁆)⁻¹ from
      (commutatorElement_inv _ _).symm, ← he]
    exact involution_binaryPow_inv hzs _
  have hbot : c.baseSquare = 1 := by
    apply binaryPow_injective hzn
    have ht := T.z1_square
    rw [hTz] at ht
    change (z 1 : G) ^ 2 = (z 0 : G) ^ c.baseSquare.val at ht
    change (z 0 : G) ^ c.baseSquare.val = (z 0 : G) ^ (1 : ZMod 2).val
    rw [← ht]
    have hconj := C.conjugation (x 0) (z 1)⁻¹
    simp only [Subgroup.coe_inv] at hconj
    rw [hCa, hx0, ite_eq_left rfl, ite_eq_left rfl, inv_inv] at hconj
    have hcomm : ⁅(z 1 : G), x 0⁆ = (z 1 : G) ^ 2 := by
      rw [show ⁅(z 1 : G), x 0⁆ = (z 1 : G) * (x 0 * (z 1 : G)⁻¹ * (x 0)⁻¹) by
        simp only [commutatorElement_def, mul_assoc], hconj, pow_two]
    rw [← hcomm, hza, hx0, ite_eq_left rfl]
  refine ⟨d, k, r, hdk, hd, hrd, c, ⟨?_, ?_, hhigh, hbase, hbot, hlow⟩, ⟨T⟩⟩
  · intro q
    let i := q.val.val.1
    let j := q.val.val.2
    have hi : i ≠ 0 := ne_of_gt q.property.2
    have hj : j ≠ 0 := ne_of_gt (q.property.2.trans q.property.1)
    have hp₀ : (c.coeff q.val).1 0 = 0 := by
      rw [hcoeff _ q.property.1, hw₀]
      change (C.squareParity (secondCommutator (x i) (x j))).toAdd = 0
      have he : C.squareParity (secondCommutator (x i) (x j)) = 1 :=
        C.squareParity_commutator_of_action_eq_one (hCa.symm ▸ hxl i hi) (hCa.symm ▸ hxl j hj)
      rw [he, toAdd_one]
    exact ⟨hp₀, noncentralCyclicStrictBit_of_chart T C.commute_second
      (fun j => by rw [hTy]; exact (y j).property)
      (fun j => by rw [hTz]; exact exponentTwoLayer_le R (z j).property)
      (by rw [hTz]; exact hzn) hhigh hbase q hp₀⟩
  · intro q
    have hp := T.lower_comm q
    rw [hTy, hTz, (C.commute_second (y q.val.val.1) (y q.val.val.2)).commutator_eq] at hp
    apply binaryPow_injective hzn
    exact hp.symm.trans (pow_zero _).symm

/-- The cyclic noncentral order-four family fits the effective two-group count. -/
theorem gWith_noncentralCyclicThirdLayerOrderFour_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasNoncentralCyclicThirdLayerOrderFour (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) :=
  gWith_noncentralCyclicFourChartCover_le_effective n hn HasNoncentralCyclicThirdLayerOrderFour
    (fun _ hG h => noncentralCyclicThirdLayerOrderFour_chart_cover hG h)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralCyclicThirdLayerOrderFour_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralCyclicThirdLayerOrderFour_le_effective
