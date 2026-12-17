module

public import Erdos1160.HigmanCentralThirdLayerFourIntrinsic
public import Erdos1160.HigmanCyclicThirdLayerFourProfiles
public import Erdos1160.HigmanCyclicThirdLayerDiagonalChart
public import Erdos1160.HigmanCyclicThirdLayerLowRankChartEffective
public import Erdos1160.HigmanCyclicThirdLayerRankOneBases
public import Erdos1160.CyclicThirdLayerPairing

import Erdos1160.CyclicThirdLayerRankOneParity
import Erdos1160.HigmanBinaryRankOneFactor

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

private theorem exists_rankOneStrictCyclicThirdLayerChart {G : FiniteGrp.{0}} {d k : ℕ}
    (hd : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (⊤ : Subgroup G)) = d)
    (hk : Module.finrank (ZMod 2) (ExponentTwoLayerSpace (exponentTwoLayer (⊤ : Subgroup G))) = k)
    (h : HasCentralCyclicThirdLayerFourRankOne G) :
    ∃ hk' : 2 ≤ k, HasCyclicRankOneStrictChart d hk' G := by
  obtain ⟨hcent, _, e, c, hc, hr⟩ := h
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace R
  let : FiniteDimensional (ZMod 2) V := Module.Finite.of_finite
  let : FiniteDimensional (ZMod 2) W := Module.Finite.of_finite
  obtain ⟨a, b, ha, hb, hab⟩ := exists_binary_rankOne_factors c.flip hr
  have hfac (u : W) (t : V) : c u t = a t * b u := by
    exact (LinearMap.congr_fun (LinearMap.congr_fun hab t) u).symm
  obtain ⟨τ, hτ, _, hzero⟩ := exists_cyclicThirdLayer_square_parity hcent
    (fun x y => commute_of_central_nextLayer_of_le_exponentTwoLayer hcent le_rfl x y) e
  have hτb := cyclicThirdLayer_rankOne_squareParity_ne e c a b τ hc hfac hzero ha hb
  obtain ⟨hd₁, hk₂, v, w, hrow, hτW⟩ := exists_cyclic_rankOne_bases_for_strictFunctional hd hk a b τ ha hb hτ hτb
  have hk₁ : 1 ≤ k := by omega
  have hdiag (i : Fin d) (u : W) :
      c u (v.symm (Pi.single i 1)) = diagonalCommutatorPairing hk₁ i (w u) :=
    (hfac _ _).trans (hrow i u)
  obtain ⟨C, hAction, hJac, hLifts, hChart⟩ :=
    exists_cyclicThirdLayer_diagonalChart_of_coordinates hk₁ v w hcent e c hc hdiag
  refine ⟨hk₂, C, ⟨?_, ?_, ?_⟩, hChart⟩
  · intro i j
    rw [hAction]
    by_cases hi : i.val = 0
    · simp [diagonalCommutatorPairing, Pi.single_apply, Fin.ext_iff, eq_comm, hi]
    · have hil : ¬ i.val < 1 := by omega
      simp [diagonalCommutatorPairing, hil, hi]
  · intro p
    let i : Fin d := ⟨0, hd₁⟩
    let j := p.val.val.1
    let m := p.val.val.2
    have hij : i < j := p.property.2
    have hjm : j < m := p.property.1
    have him := hij.trans hjm
    have h := congrFun hJac ⟨(i, j, m), hij, hjm⟩
    change diagonalCommutatorPairing hk₁ i (C.coeff ⟨(j, m), hjm.le⟩).1 +
      diagonalCommutatorPairing hk₁ j (C.coeff ⟨(i, m), him.le⟩).1 +
      diagonalCommutatorPairing hk₁ m (C.coeff ⟨(i, j), hij.le⟩).1 = 0 at h
    have hi : i.val < 1 := Nat.zero_lt_succ 0
    have hj : ¬ j.val < 1 := Nat.not_lt.mpr (Nat.succ_le_of_lt hij)
    have hm : ¬ m.val < 1 := Nat.not_lt.mpr (Nat.succ_le_of_lt him)
    simpa only [diagonalCommutatorPairing, dite_eq_left hi, dite_eq_right hj, dite_eq_right hm,
      LinearMap.zero_apply, LinearMap.proj_apply, add_zero] using h
  · intro p hp
    obtain ⟨x, y, hlift⟩ := hLifts p hp
    have h := hzero x y
    rw [hτW, ← hlift] at h
    exact h

private theorem two_le_rank_of_noncentral_secondLayer {G : FiniteGrp.{0}}
    (h : ¬ exponentTwoLayer (⊤ : Subgroup G) ≤ center G) : 2 ≤ Group.rank G := by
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
  apply h
  intro x _
  exact mem_center_iff.mpr (fun g => mul_comm g x)

/-- The cyclic rank-one group admits a low-rank chart with
the two quotient dimensions constrained by its order. -/
theorem exists_lowRankCyclicThirdLayerChart_of_rankOne {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasCentralCyclicThirdLayerFourRankOne G) :
    ∃ d k : ℕ, d + k + 2 = n ∧ 2 ≤ d ∧ 2 ≤ k ∧ HasLowRankCyclicThirdLayerChart d k G := by
  let d := Group.rank G
  let k := n - d - 2
  have hK := card_thirdLayer_of_cyclicFour h.2.2.choose
  have hd : d + 2 ≤ n := rank_add_two_le_of_thirdLayer hG hK
  have hs : (2 + k) + d = n := by
    dsimp [k]
    omega
  have hG' : Nat.card G = 2 ^ ((2 + k) + d) := hG.trans (congrArg (2 ^ ·) hs.symm)
  obtain ⟨hv, hw⟩ := thirdLayer_dimensions_of_order hG' (rfl : Group.rank G = d) hK
  obtain ⟨h2k, hc⟩ := exists_rankOneStrictCyclicThirdLayerChart hv hw h
  exact ⟨d, k, by omega, two_le_rank_of_noncentral_secondLayer h.2.1, h2k, h2k, Or.inl hc⟩

/-- Count the actual groups with cyclic rank-one action using the distinct
action and square functionals to omit strict lower coordinates. -/
theorem gWith_centralCyclicThirdLayerFourRankOne_le {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    gWith (fun G => Group.rank G = d ∧ HasCentralCyclicThirdLayerFourRankOne G) (2 ^ ((2 + k) + d)) ≤
      2 ^ ((k + 2) * (d * (d + 1) / 2) + 2 * k - (d - 2) ^ 2) := by
  let n := 2 ^ ((2 + k) + d)
  let P (G : FiniteGrp.{0}) := Group.rank G = d ∧ HasCentralCyclicThirdLayerFourRankOne G
  have hcover : classesWith P n ⊆ classesWith (HasCyclicRankOneStrictChart d hk) n := by
    rintro _ ⟨G, ⟨hcard, hRank, hp⟩, rfl⟩
    have hK := card_thirdLayer_of_cyclicFour hp.2.2.choose
    obtain ⟨hv, hw⟩ := thirdLayer_dimensions_of_order hcard hRank hK
    obtain ⟨_, hChart⟩ := exists_rankOneStrictCyclicThirdLayerChart hv hw hp
    exact ⟨G, ⟨hcard, hChart⟩, rfl⟩
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ n)).trans (gWith_cyclicRankOneStrictChart_le hd hk)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_centralCyclicThirdLayerFourRankOne_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralCyclicThirdLayerFourRankOne_le
