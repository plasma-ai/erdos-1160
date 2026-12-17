module

public import Erdos1160.HigmanNoncentralThirdLayerFourAttachment
public import Erdos1160.HigmanNoncentralThirdLayerFourBasis
public import Erdos1160.HigmanNoncentralThirdLayerFourExhaustion
public import Erdos1160.HigmanNoncentralThirdLayerFourEffective
public import Erdos1160.HigmanCentralThirdLayerFourIntrinsic

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

open CyclicChartAttachment

private theorem secondClass_commutator_swap {G : Type*} [Group G] (a b : G) :
    secondClass (secondCommutator a b) = secondClass (secondCommutator b a) := by
  let R := SecondLayer G
  let q := QuotientGroup.mk' ((ThirdLayer G).subgroupOf R)
  change Additive.ofMul (q (secondCommutator a b)) = Additive.ofMul (q (secondCommutator b a))
  have h : secondCommutator a b = (secondCommutator b a)⁻¹ := Subtype.ext (commutatorElement_inv b a).symm
  rw [h, map_inv]
  congr 1
  exact inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using exponentTwoLayerQuotient_sq R (q (secondCommutator b a)))

/-- Every actual group in the high-rank profile admits a counted chart. -/
theorem noncentralThirdLayerOrderFourHighRank_chart_cover (G : FiniteGrp.{0}) {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasNoncentralThirdLayerOrderFourHighRank G) :
    ∃ d k : ℕ, d + k + 2 = n ∧ 3 ≤ d ∧ 3 ≤ k ∧ HasHighRankNoncentralFourChart d k G := by
  obtain ⟨hK, hnc, p, c, ⟨hp, hc, hJac⟩, hr⟩ := h
  let d := Group.rank G
  let k := n - d - 2
  have hd₂ : d + 2 ≤ n := rank_add_two_le_of_thirdLayer hG hK
  have hdk : d + k + 2 = n := by dsimp [k]; omega
  have hs : (2 + k) + d = n := by omega
  obtain ⟨hd, hk⟩ := thirdLayer_dimensions_of_order (hG.trans (congrArg (2 ^ ·) hs.symm))
    (rfl : Group.rank G = d) hK
  let _ : Finite (FirstSpace G) := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let _ : Finite (SecondSpace G) := finite_exponentTwoLayerSpace (SecondLayer G)
  let _ : FiniteDimensional (ZMod 2) (FirstSpace G) := Module.Finite.of_finite
  let _ : FiniteDimensional (ZMod 2) (SecondSpace G) := Module.Finite.of_finite
  obtain ⟨r, hrd, hrk, hrank, vB, w, hDiagonal⟩ :=
    exists_diagonalCommutatorPairing_bases c.flip hd hk
  have hr' : 3 ≤ r := by rwa [hrank]
  let v := vB.equivFun
  obtain ⟨x, y, hx, hy⟩ := exists_noncentralFour_basis_lifts v w
  have hv (i : Fin d) : firstClass (x i) = vB i := by
    have hunit : v (vB i) = Pi.single i 1 := by
      ext j
      simp only [v, Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
    exact v.injective ((hx i).trans hunit.symm)
  have hDiag (i : Fin d) (u : SecondLayer G) :
      c (secondClass u) (firstClass (x i)) = diagonalCommutatorPairing hrk i (w (secondClass u)) := by
    rw [hv]
    exact hDiagonal i (secondClass u)
  let hpG : IsPGroup 2 G := IsPGroup.of_card hG
  have hL := exponentTwoLayer_card_two_of_noncentral_card_four hpG (ThirdLayer G) hK hnc
  obtain ⟨z, _, hz, hz0p, hz1p, hcent, _, hz0, hz1, hzL, _, _, _, _⟩ :=
    exists_noncentralFour_bottom_basis hpG hK hnc p hp
  have hYY (a b : SecondLayer G) : ⁅(a : G), (b : G)⁆ ∈ FourthLayer G :=
    secondLayer_commutator_le_fourthLayer (commutator_mem_commutator a.property b.property)
  have hXZ (g : G) : ⁅g, (z 1 : G)⁆ ∈ FourthLayer G := by
    rw [← commutatorElement_inv (z 1 : G) g]
    exact (FourthLayer G).inv_mem (mem_sup_left (commutator_mem_commutator (z 1).property (mem_top g)))
  obtain ⟨C, T, _, _, _, hCoeff, _, hProj⟩ := exists_noncentralFourChart_of_lifts v w x y hx hy
    z hz p hz0p hz1p hcent hz0 hzL hz1 (fun j => secondLayer_commute_thirdLayer_of_fourthLayer_card_two hL (y j) (z 1))
    hYY hXZ
  refine ⟨d, k, hdk, hr'.trans hrd, hr'.trans hrk, r, hr', hrd, hrk, C, ⟨?_, ?_⟩, ⟨T⟩⟩
  · intro i j
    rw [hProj, ← hc, hDiag, hy]
  · funext t
    rcases t with ⟨⟨i, j, l⟩, ⟨hij, hjl⟩⟩
    have hil := hij.trans hjl
    change diagonalCommutatorPairing hrk i (C.coeff ⟨(j, l), hjl.le⟩).1 +
      diagonalCommutatorPairing hrk j (C.coeff ⟨(i, l), hil.le⟩).1 +
      diagonalCommutatorPairing hrk l (C.coeff ⟨(i, j), hij.le⟩).1 = 0
    rw [hCoeff _ hjl, hCoeff _ hil, hCoeff _ hij, secondClass_commutator_swap (x i) (x l),
      ← hDiag, ← hDiag, ← hDiag]
    exact hJac (x i) (x j) (x l)

/-- The verified chart count for the intrinsic high-rank noncentral profile. -/
theorem gWith_noncentralThirdLayerOrderFourHighRank_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasNoncentralThirdLayerOrderFourHighRank (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) :=
  gWith_highRankNoncentralFourChartCover_le_effective n hn _
    (fun G hG h => noncentralThirdLayerOrderFourHighRank_chart_cover G hG h)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_noncentralThirdLayerOrderFourHighRank_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralThirdLayerOrderFourHighRank_le_effective
