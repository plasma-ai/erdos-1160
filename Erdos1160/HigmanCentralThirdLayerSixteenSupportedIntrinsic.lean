module

public import Erdos1160.HigmanCentralElementaryThirdLayerScalarChart
public import Erdos1160.HigmanCentralThirdLayerSixteenFixedTailCount
public import Erdos1160.HigmanCentralThirdLayerSixteenIntrinsic
public import Erdos1160.HigmanCyclicChartAttachmentBasics

import Erdos1160.BinaryEightRowCoordinates
import Erdos1160.BinaryTailAlternatingBasis
import Erdos1160.HigmanUpperCommutatorAlternatingForm

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped BigOperators

namespace Erdos1160.Higman

open CyclicChartAttachment

local notation "𝔽₂" => ZMod 2

/-- A scalar of rank two detects every lower coordinate on which the mixed
commutator pairing can be nonzero. -/
def HasCentralThirdLayerRankTwoSupported (t : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ThirdLayer G ≤ center G ∧
    ∃ (e : CentralElementaryThirdLayerCoordinates t G) (c : CentralElementaryThirdLayerPairing t G),
      RepresentsCentralElementaryThirdLayerPairing e c ∧ Module.finrank 𝔽₂ (c.compr₂ (LinearMap.proj 0)).flip.range = 2 ∧
      (c.compr₂ (LinearMap.proj 0)).ker ≤ c.ker

/-- The supported mixed pairing for a central third layer of order sixteen. -/
def HasCentralThirdLayerSixteenRankTwoSupported (G : FiniteGrp.{0}) : Prop :=
  HasCentralThirdLayerRankTwoSupported 3 G

private theorem scalar_eq_zero_of_supported_basis {V : Type*} [AddCommGroup V] [Module 𝔽₂ V]
    {d a : ℕ} (ha : a ≤ d) (v : V ≃ₗ[𝔽₂] (Fin d → 𝔽₂)) (f : V →ₗ[𝔽₂] 𝔽₂)
    (h : ∀ i : Fin d, a ≤ i.val → f (v.symm (Pi.single i 1)) = 0) (x : V)
    (hx : ∀ i : Fin a, v x (Fin.castLE ha i) = 0) : f x = 0 := by
  have he : (∑ i : Fin d, v x i • Pi.single i (1 : 𝔽₂)) = v x := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun 𝔽₂ (Fin d)).sum_repr (v x)
  calc
    _ = (f.comp v.symm.toLinearMap) (v x) := by rw [LinearMap.comp_apply, LinearEquiv.coe_coe, v.symm_apply_apply]
    _ = (f.comp v.symm.toLinearMap) (∑ i, v x i • Pi.single i (1 : 𝔽₂)) := congrArg _ he.symm
    _ = _ := by
      simp only [map_sum, map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe]
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i.val < a
      · have hxi : v x i = 0 := hx ⟨i.val, hi⟩
        rw [hxi, zero_smul]
      · rw [h i (Nat.le_of_not_gt hi), smul_zero]

set_option maxHeartbeats 1200000 in
/-- A supported actual group admits the normalized chart while retaining
proper mixed spans. A third lower coordinate supplies the alternating table. -/
theorem rankTwoSupported_tail_chart_cover {G : FiniteGrp.{0}} {d k t : ℕ}
    (hG : Nat.card G = 2 ^ ((t + 1 + k) + d)) (hdG : Group.rank G = d) (hk₃ : 3 ≤ k)
    (h : HasCentralThirdLayerRankTwoSupported t G) :
    ∃ u : ℕ, 2 ≤ d ∧ 2 * u ≤ d - min ((t + 1) * 2) d ∧ HasSupportedTailChart d t hk₃ u G := by
  obtain ⟨hcent, e, c, hc, hrank, hker⟩ := h
  let R := SecondLayer G
  let K := ThirdLayer G
  let V := FirstSpace G
  let W := SecondSpace G
  have hK : Nat.card K = 2 ^ (t + 1) := by
    rw [Nat.card_congr e.toEquiv]
    change Nat.card (Fin (t + 1) → 𝔽₂) = 2 ^ (t + 1)
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  obtain ⟨hd, hk⟩ := thirdLayer_dimensions_of_order hG hdG hK
  let : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite W := finite_exponentTwoLayerSpace R
  let : Module.Finite 𝔽₂ V := Module.Finite.of_finite
  let : Module.Finite 𝔽₂ W := Module.Finite.of_finite
  obtain ⟨s, hsd, hsk, hs, bV, w, hb⟩ :=
    exists_diagonalCommutatorPairing_bases (c.compr₂ (LinearMap.proj 0)).flip hd hk
  have hs₂ : s = 2 := hs.trans hrank
  clear hs
  subst s
  let v₀ := bV.equivFun
  have hDiag₀ (i : Fin d) (y : W) : c y (v₀.symm (Pi.single i 1)) 0 = diagonalCommutatorPairing hsk i (w y) := by
    have hi : v₀.symm (Pi.single i 1) = bV i := by
      apply v₀.injective
      rw [LinearEquiv.apply_symm_apply]
      ext j
      simp only [Pi.single_apply, v₀, Module.Basis.equivFun_self, eq_comm]
    rw [hi]
    exact hb i y
  have hExterior (j : Fin k) (hj : 2 ≤ j.val) : c (w.symm (Pi.single j 1)) = 0 := by
    apply LinearMap.mem_ker.mp (hker ?_)
    apply LinearMap.mem_ker.mpr
    apply bV.ext
    intro i
    change c (w.symm (Pi.single j 1)) (bV i) 0 = 0
    have he := hb i (w.symm (Pi.single j 1))
    rw [LinearEquiv.apply_symm_apply] at he
    change c (w.symm (Pi.single j 1)) (bV i) 0 = diagonalCommutatorPairing hsk i (Pi.single j 1) at he
    rw [he]
    by_cases hi : i.val < 2
    · have hne : (⟨i.val, hi.trans_le hsk⟩ : Fin k) ≠ j := by
        intro he
        have h := congrArg Fin.val he
        change i.val = j.val at h
        omega
      rw [diagonalCommutatorPairing, dite_eq_left hi]
      exact Pi.single_eq_of_ne hne 1
    · simp [diagonalCommutatorPairing, hi]
  let f (l : Fin t) (j : Fin 2) : V →ₗ[𝔽₂] 𝔽₂ :=
    (LinearMap.proj l.succ).comp (c (w.symm (Pi.single (Fin.castLE hsk j) 1)))
  obtain ⟨v, hv₀, hv⟩ := exists_binaryRowCoordinates_preserving_first_two hsd v₀ f
  let a := min ((t + 1) * 2) d
  let hAD : a ≤ d := min_le_right _ _
  let j₀ : Fin k := ⟨2, hk₃⟩
  let τ := (LinearMap.proj j₀).comp w.toLinearMap
  obtain ⟨B, hAlt, hB⟩ := exists_upperCommutatorAlternatingForm τ
  let B₀ := B.compl₁₂ v.symm.toLinearMap v.symm.toLinearMap
  have hAlt₀ : B₀.IsAlt := fun x => hAlt.self_eq_zero (v.symm x)
  obtain ⟨u, ht, vTail, hu, hform⟩ := exists_binaryTailAlternatingBasis hAD B₀ hAlt₀
  let v' := v.trans vTail
  have hHead (x : V) (i : Fin a) : v' x (Fin.castLE hAD i) = v x (Fin.castLE hAD i) := hu (v x) i
  have ha₂ : 2 ≤ a := le_min (by omega) hsd
  have hHead₂ (x : V) (i : Fin 2) : v' x (Fin.castLE hsd i) = v₀ x (Fin.castLE hsd i) :=
    (hHead x (Fin.castLE ha₂ i)).trans (hv₀ x i)
  have hDiag (i : Fin d) (y : W) : c y (v'.symm (Pi.single i 1)) 0 = diagonalCommutatorPairing hsk i (w y) := by
    let L : V →ₗ[𝔽₂] 𝔽₂ := (LinearMap.proj (0 : Fin (t + 1))).comp (c y)
    have hL (r : Fin d) (hr : 2 ≤ r.val) : L (v₀.symm (Pi.single r 1)) = 0 := by
      change c y (v₀.symm (Pi.single r 1)) 0 = 0
      rw [hDiag₀, diagonalCommutatorPairing, dite_eq_right (Nat.not_lt.mpr hr), LinearMap.zero_apply]
    have h := scalar_eq_zero_of_supported_basis hsd v₀ L hL
      (v'.symm (Pi.single i 1) - v₀.symm (Pi.single i 1)) (fun j => by
        rw [map_sub, Pi.sub_apply, ← hHead₂ (v'.symm (Pi.single i 1)) j,
          v'.apply_symm_apply, v₀.apply_symm_apply, sub_self])
    rw [map_sub] at h
    exact (sub_eq_zero.mp h).trans (hDiag₀ i y)
  have hTail (i : Fin d) (hi : a ≤ i.val) (l : Fin t) (j : Fin 2) :
      f l j (v'.symm (Pi.single i 1)) = 0 := by
    apply scalar_eq_zero_of_supported_basis hAD v (f l j) (hv l j) _
    intro p
    rw [← hHead (v'.symm (Pi.single i 1)) p, v'.apply_symm_apply]
    apply Pi.single_eq_of_ne
    intro he
    have h := congrArg Fin.val he
    change p.val = i.val at h
    omega
  obtain ⟨C, x, hA, hx, hcoeff, hJac, hChart⟩ :=
    exists_centralThirdLayerChart_with_strict_basis_coefficients_of_coordinates v' w hcent e c hc
  have hAct₀ (i : Fin d) (j : Fin k) : C.action i j 0 = diagonalCommutatorPairing hsk i (Pi.single j 1) := by
    rw [hA, hDiag, LinearEquiv.apply_symm_apply]
  have hD (i : Fin d) (y : Fin k → 𝔽₂) :
      c (w.symm y) (v'.symm (Pi.single i 1)) 0 = diagonalCommutatorPairing hsk i y := by
    simpa only [LinearEquiv.apply_symm_apply] using hDiag i (w.symm y)
  have hJac₀ : jacobiCoefficientMap (diagonalCommutatorPairing hsk) (fun p => (C.coeff p).1) = 0 := by
    funext q
    change diagonalCommutatorPairing hsk q.val.1 (C.coeff ⟨(q.val.2.1, q.val.2.2), q.property.2.le⟩).1 +
      diagonalCommutatorPairing hsk q.val.2.1 (C.coeff ⟨(q.val.1, q.val.2.2), (q.property.1.trans q.property.2).le⟩).1 +
      diagonalCommutatorPairing hsk q.val.2.2 (C.coeff ⟨(q.val.1, q.val.2.1), q.property.1.le⟩).1 = 0
    simp only [← hD]
    exact congrFun (hJac q) 0
  have hActions (l : Fin t) : HasBinaryArraySupport a 2 (fun i j => C.action i j l.succ) := by
    intro i j h
    change C.action i j l.succ = 0
    rw [hA]
    by_cases hj : 2 ≤ j.val
    · rw [hExterior j hj, LinearMap.zero_apply]
      rfl
    · let j' : Fin 2 := ⟨j.val, Nat.lt_of_not_ge hj⟩
      exact hTail i (h.resolve_right hj) l j'
  have hTailCoeff (p : SixteenTailPair d a) :
      (C.coeff (sixteenTailPairEmbedding hAD p)).1 j₀ = binaryAlternatingEntry u p.val.1.val p.val.2.val := by
    let q := sixteenTailPairEmbedding hAD p
    have hp : q.val.1 < q.val.2 := by
      change a + p.val.1.val < a + p.val.2.val
      exact Nat.add_lt_add_left p.property _
    change (C.coeff q).1 j₀ = _
    rw [hcoeff q hp]
    change τ (secondClass (secondCommutator (x q.val.1) (x q.val.2))) = _
    rw [← hB]
    rw [show firstClass (x q.val.1) = v'.symm (Pi.single q.val.1 1) from hx q.val.1,
      show firstClass (x q.val.2) = v'.symm (Pi.single q.val.2 1) from hx q.val.2]
    exact hform p.val.1 p.val.2
  exact ⟨u, hsd, ht, C, ⟨⟨hAct₀, hJac₀⟩, hActions, hTailCoeff⟩, hChart⟩

/-- The diagonal rank-two chart also applies when there are only two lower columns. -/
theorem rankTwoSupported_diagonal_chart_cover {G : FiniteGrp.{0}} {d k t : ℕ}
    (hG : Nat.card G = 2 ^ ((t + 1 + k) + d)) (hdG : Group.rank G = d)
    (h : HasCentralThirdLayerRankTwoSupported t G) :
    ∃ hk : 2 ≤ k, 2 ≤ d ∧ HasDiagonalFirstScalarChart d t hk G := by
  obtain ⟨hcent, e, c, hc, hrank, _⟩ := h
  have hK : Nat.card (ThirdLayer G) = 2 ^ (t + 1) := by
    rw [Nat.card_congr e.toEquiv]
    change Nat.card (Fin (t + 1) → 𝔽₂) = 2 ^ (t + 1)
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  obtain ⟨hd, hk⟩ := thirdLayer_dimensions_of_order hG hdG hK
  let : Finite (FirstSpace G) := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let : Finite (SecondSpace G) := finite_exponentTwoLayerSpace (SecondLayer G)
  let : Module.Finite 𝔽₂ (FirstSpace G) := Module.Finite.of_finite
  let : Module.Finite 𝔽₂ (SecondSpace G) := Module.Finite.of_finite
  obtain ⟨s, hsd, hsk, hs, bV, w, hb⟩ :=
    exists_diagonalCommutatorPairing_bases (c.compr₂ (LinearMap.proj 0)).flip hd hk
  have hs₂ : s = 2 := hs.trans hrank
  clear hs
  subst s
  let v := bV.equivFun
  have hD (i : Fin d) (y : Fin k → 𝔽₂) :
      c (w.symm y) (v.symm (Pi.single i 1)) 0 = diagonalCommutatorPairing hsk i y := by
    have hi : v.symm (Pi.single i 1) = bV i := by
      apply v.injective
      rw [LinearEquiv.apply_symm_apply]
      ext j
      simp only [Pi.single_apply, v, Module.Basis.equivFun_self, eq_comm]
    rw [hi]
    have he := hb i (w.symm y)
    rwa [LinearEquiv.apply_symm_apply] at he
  obtain ⟨C, hA, hJac, hChart⟩ := exists_centralThirdLayerChart_with_jacobi_of_coordinates v w hcent e c hc
  refine ⟨hsk, hsd, C, ⟨?_, ?_⟩, hChart⟩
  · intro i j
    rw [hA, hD]
  · funext q
    change diagonalCommutatorPairing hsk q.val.1 (C.coeff ⟨(q.val.2.1, q.val.2.2), q.property.2.le⟩).1 +
      diagonalCommutatorPairing hsk q.val.2.1 (C.coeff ⟨(q.val.1, q.val.2.2), (q.property.1.trans q.property.2).le⟩).1 +
      diagonalCommutatorPairing hsk q.val.2.2 (C.coeff ⟨(q.val.1, q.val.2.1), q.property.1.le⟩).1 = 0
    simp only [← hD]
    exact congrFun (hJac q) 0

/-- The normalized tail chart for a central third layer of order sixteen. -/
theorem sixteenRankTwoSupported_tail_chart_cover {G : FiniteGrp.{0}} {d k : ℕ}
    (hG : Nat.card G = 2 ^ ((4 + k) + d)) (hdG : Group.rank G = d) (hk₃ : 3 ≤ k)
    (h : HasCentralThirdLayerSixteenRankTwoSupported G) :
    ∃ t : ℕ, 2 ≤ d ∧ 2 * t ≤ d - min 8 d ∧ HasSixteenSupportedTailChart d hk₃ t G :=
  rankTwoSupported_tail_chart_cover hG hdG hk₃ h

/-- The diagonal rank-two chart for a central third layer of order sixteen. -/
theorem sixteenRankTwoSupported_diagonal_chart_cover {G : FiniteGrp.{0}} {d k : ℕ}
    (hG : Nat.card G = 2 ^ ((4 + k) + d)) (hdG : Group.rank G = d)
    (h : HasCentralThirdLayerSixteenRankTwoSupported G) :
    ∃ hk : 2 ≤ k, 2 ≤ d ∧ HasDiagonalFirstScalarChart d 3 hk G :=
  rankTwoSupported_diagonal_chart_cover hG hdG h

/-- The supported mixed pairing for a central third layer of order thirty-two. -/
abbrev HasCentralThirdLayerThirtyTwoRankTwoSupported := HasCentralThirdLayerRankTwoSupported 4

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.sixteenRankTwoSupported_tail_chart_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.sixteenRankTwoSupported_tail_chart_cover

/-- info: 'Erdos1160.Higman.sixteenRankTwoSupported_diagonal_chart_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.sixteenRankTwoSupported_diagonal_chart_cover
