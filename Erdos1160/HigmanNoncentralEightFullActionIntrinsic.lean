module

public import Erdos1160.HigmanNoncentralEightActionCoordinates
public import Erdos1160.HigmanNoncentralThirdLayerEightBottomBasis
public import Erdos1160.NoncentralThirdLayerFullActionRadical
public import Erdos1160.HigmanNoncentralEightBases
public import Erdos1160.HigmanNoncentralThirdLayerEightAttachment
public import Erdos1160.HigmanNoncentralThirdLayerEightFullActionEffective
public import Erdos1160.HigmanNoncentralThirdLayerEightFullActionProfiles
public import Erdos1160.HigmanNoncentralEightRankTwoReconstruction

import Erdos1160.HigmanNoncentralCyclicStrictAttachment
import Erdos1160.HigmanCentralThirdLayerFourIntrinsic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement BigOperators

namespace Erdos1160.Higman

open CyclicChartAttachment

local notation "𝔽₂" => ZMod 2

private theorem first_coordinates_zero_of_kernel {W X : Type*} [AddCommGroup W] [Module 𝔽₂ W]
    [AddCommGroup X] [Module 𝔽₂ X] {B : W →ₗ[𝔽₂] X} {r k : ℕ}
    (bW : Module.Basis (Fin (r + k)) 𝔽₂ W) (bS : Module.Basis (Fin k) 𝔽₂ B.ker)
    (hS : ∀ j : Fin k, bW (j.natAdd r) = (bS j : W)) (u : B.ker) (l : Fin r) :
    bW.equivFun (u : W) (l.castAdd k) = 0 := by
  let f : B.ker →ₗ[𝔽₂] 𝔽₂ := (LinearMap.proj (l.castAdd k)).comp (bW.equivFun.toLinearMap.comp B.ker.subtype)
  have hz : f = 0 := by
    apply bS.ext
    intro j
    change bW.equivFun (bS j : W) (l.castAdd k) = 0
    rw [← hS, Module.Basis.equivFun_self]
    have hn : j.natAdd r ≠ l.castAdd k := by
      intro h
      have he : r + j.val = l.val := congrArg Fin.val h
      have hl := l.isLt
      omega
    simp [hn]
  exact congrArg (fun g : B.ker →ₗ[𝔽₂] 𝔽₂ => g u) hz

private theorem equiv_involution_pow {G : Type*} [Group G] {L : Subgroup G}
    (e : L ≃* Multiplicative (ZMod 2)) {u : L} (hu : e u = Multiplicative.ofAdd 1) (b : ZMod 2) :
    ((e.symm (Multiplicative.ofAdd b)) : G) = (u : G) ^ b.val := by
  rcases zmod_two_cases b with rfl | rfl
  · change ((e.symm 1) : G) = (u : G) ^ 0
    rw [e.symm.map_one, pow_zero]
    rfl
  · have h : e.symm (Multiplicative.ofAdd 1) = u :=
      e.injective ((e.apply_symm_apply _).trans hu.symm)
    change ((e.symm (Multiplicative.ofAdd 1)) : G) = (u : G) ^ 1
    rw [h, pow_one]

private theorem rank_add_three_le_of_orderEight_thirdLayer {G : FiniteGrp.{0}} {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (hK : Nat.card (ThirdLayer G) = 8) : Group.rank G + 3 ≤ n := by
  let R := SecondLayer G
  have hIdx : R.index = 2 ^ Group.rank G := index_exponentTwoLayer_top_of_isPGroup (IsPGroup.of_card hG)
  have hRc : 2 ^ 3 ≤ Nat.card R := hK.symm.trans_le (Subgroup.card_le_of_le (exponentTwoLayer_le R))
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  calc
    2 ^ (Group.rank G + 3) = 2 ^ 3 * R.index := by rw [pow_add, hIdx, mul_comm]
    _ ≤ Nat.card R * R.index := Nat.mul_le_mul_right _ hRc
    _ = 2 ^ n := R.card_mul_index.trans hG

set_option maxHeartbeats 1000000 in
private theorem secondLayer_center_index_of_alternating_form {G : Type*} [Group G] [Finite G]
    (eR : (FourthLayer G).subgroupOf (SecondLayer G) ≃* Multiplicative 𝔽₂)
    (B : LinearMap.BilinForm 𝔽₂ (SecondSpace G))
    (hmem : ∀ r s : SecondLayer G, ⁅r, s⁆ ∈ (FourthLayer G).subgroupOf (SecondLayer G))
    (hB : ∀ r s : SecondLayer G,
      B (secondClass r) (secondClass s) = (eR ⟨⁅r, s⁆, hmem r s⟩).toAdd) :
    (center (SecondLayer G)).index = 2 ^ Module.finrank 𝔽₂ B.range := by
  let R := SecondLayer G
  let K := ThirdLayer G
  let W := SecondSpace G
  let _ : Finite W := finite_exponentTwoLayerSpace R
  let _ : FiniteDimensional 𝔽₂ W := Module.Finite.of_finite
  let q : R →* Multiplicative W := QuotientGroup.mk' (K.subgroupOf R)
  let f : R →* Multiplicative B.range := (B.rangeRestrict.toAddMonoidHom.toMultiplicative).comp q
  have hf : Function.Surjective f := by
    intro z
    obtain ⟨u, hu⟩ := B.surjective_rangeRestrict z.toAdd
    obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (K.subgroupOf R) (Multiplicative.ofAdd u)
    refine ⟨g, ?_⟩
    change Multiplicative.ofAdd (B.rangeRestrict (q g).toAdd) = z
    rw [show q g = Multiplicative.ofAdd u from hg, toAdd_ofAdd, hu, ofAdd_toAdd]
  have hker : f.ker = center R := by
    ext u
    have hfu : f u = 1 ↔ secondClass u ∈ B.ker := by
      change Multiplicative.ofAdd (B.rangeRestrict (secondClass u)) = Multiplicative.ofAdd 0 ↔ _
      rw [Multiplicative.ofAdd.injective.eq_iff, LinearMap.mem_ker]
      exact ⟨fun h => congrArg (fun t : B.range => t.val) h, fun h => Subtype.ext h⟩
    have hc : secondClass u ∈ B.ker ↔ ∀ t : R, Commute (u : G) (t : G) :=
      secondLayer_quotient_mem_ker_form_iff_commute eR B hmem hB u
    rw [MonoidHom.mem_ker, hfu, hc, mem_center_iff]
    exact ⟨fun h t => Subtype.ext (h t).symm.eq, fun h t => congrArg Subtype.val (h t).symm⟩
  have hi := Subgroup.index_ker (G := R) (G' := Multiplicative B.range) f
  have hrange := MonoidHom.range_eq_top_of_surjective (G := R) (N := Multiplicative B.range) f hf
  rw [← hker, hi, hrange, Subgroup.card_top]
  change Nat.card B.range = _
  let : Module.Free 𝔽₂ B.range := Module.Free.of_divisionRing 𝔽₂ B.range
  let E : B.range ≃ₗ[𝔽₂] (Fin (Module.finrank 𝔽₂ B.range) → 𝔽₂) :=
    (Module.finBasis 𝔽₂ B.range).equivFun
  rw [Nat.card_congr E.toEquiv, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

private theorem secondClass_of_reversed_commutator {G : Type*} [Group G] (a b : G) :
    secondClass (secondCommutator a b) = secondClass (secondCommutator b a) := by
  let R := SecondLayer G
  let q := QuotientGroup.mk' ((ThirdLayer G).subgroupOf R)
  change Additive.ofMul (q (secondCommutator a b)) = Additive.ofMul (q (secondCommutator b a))
  have h : secondCommutator a b = (secondCommutator b a)⁻¹ := Subtype.ext (commutatorElement_inv b a).symm
  rw [h, map_inv]
  congr 1
  exact inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using exponentTwoLayerQuotient_sq R (q (secondCommutator b a)))

set_option maxHeartbeats 600000 in
/-- The full conjugation action allows simultaneous normalization of the
upper character, the lower commutator form and the residual mixed action. -/
theorem noncentralThirdLayerOrderEightFullAction_chart_cover_with_rank_two_recovery (G : FiniteGrp.{0}) {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasNoncentralThirdLayerOrderEightFullAction G) :
    ∃ d k p s : ℕ, d + k + 3 = n ∧ 2 ≤ d ∧ 2 * p ≤ k ∧ s ≤ d - 2 ∧ s ≤ k - 2 * p ∧
      (p = 0 ↔ IsMulCommutative (SecondLayer G)) ∧
      (center (SecondLayer G)).index = 2 ^ (2 * p) ∧
      ∃ (c : NoncentralEightRelatorData d k) (g : NoncentralEightChart c G),
        FullActionNonabelianNoncentralEightRelators p s c ∧
        (∀ j, g.y j ∈ SecondLayer G) ∧ (∀ i, g.z i ∈ SecondLayer G) ∧
        Function.Injective (bitWord g.z) ∧
        (p = 1 → ∀ q : FullActionEightStrictPair d, (c.coeff q.val).2 1 = rankTwoEightStrictBit c q) := by
  classical
  obtain ⟨hK, hL, hfix⟩ := h
  let R := SecondLayer G
  let K := ThirdLayer G
  let L := FourthLayer G
  let T := ExponentTwoLayerSpace K
  let V := FirstSpace G
  let W := SecondSpace G
  let _ : Finite V := finite_exponentTwoLayerSpace (⊤ : Subgroup G)
  let _ : Finite W := finite_exponentTwoLayerSpace R
  let _ : FiniteDimensional 𝔽₂ V := Module.Finite.of_finite
  let _ : FiniteDimensional 𝔽₂ W := Module.Finite.of_finite
  let D := Group.rank G
  let M := n - D - 3
  have hD₃ : D + 3 ≤ n := rank_add_three_le_of_orderEight_thirdLayer hG hK
  have hOrder : (3 + M) + D = n := by dsimp [M]; omega
  obtain ⟨hDV, hMW⟩ := thirdLayer_dimensions_of_order (hG.trans (congrArg (2 ^ ·) hOrder.symm))
    (rfl : Group.rank G = D) (t := 3) hK
  obtain ⟨e, bT, a, ha, hA, hAker⟩ := exists_noncentralEight_action_coordinates hK hL hfix
  have h₂D : 2 ≤ D := by
    have h := a.finrank_le_finrank_of_surjective ha
    rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hDV] at h
  let d := D - 2
  have hd : Module.finrank 𝔽₂ V = 2 + d := by rw [hDV]; dsimp [d]; omega
  let hLR : L ≤ R := (exponentTwoLayer_le K).trans (exponentTwoLayer_le R)
  let eR : L.subgroupOf R ≃* Multiplicative 𝔽₂ := (subgroupOfEquivOfLe hLR).trans e
  obtain ⟨B, hmem, hAlt, hB, hAbel⟩ := exists_orderEight_lower_alternating_form hL e
  let r := Module.finrank 𝔽₂ B.range
  let k := M - r
  have hrM : r ≤ M := by
    have h := B.finrank_range_add_finrank_ker
    rw [hMW] at h
    dsimp [r]
    omega
  have hk : Module.finrank 𝔽₂ W = r + k := by rw [hMW]; dsimp [k]; omega
  obtain ⟨t, ht⟩ := exists_full_thirdLayer_action_radical_pairing hL hfix eR B hmem hB a hAker e
  obtain ⟨s, hsd, hsk, _, p, hp, bV, bW, bH, bS, hVL, hVR, hωW, hVH, hWS, hT⟩ :=
    exists_noncentralEight_bases a ha B hAlt (rfl : Module.finrank 𝔽₂ B.range = r) t hd hk
  obtain ⟨z, l, hz₀, hl, hzb, hzProj, _, hLword⟩ :=
    exists_orderEight_bottom_word_basis K hK hL e bT.equivFun
  let v := bV.equivFun
  let w := bW.equivFun
  obtain ⟨x, y, hx, hy⟩ := exists_noncentralFour_basis_lifts v w
  have hzL : (z 0 : G) ∈ L := by rw [hz₀]; exact l.property
  obtain ⟨C, chart, hxT, hyT, hzT, hCoeff, hDiag⟩ :=
    exists_noncentralEightChart_of_lifts v w x y hx hy z hzb hL hzL hLword
  have hUnitV (i : Fin (2 + d)) : firstClass (x i) = bV i := by
    apply v.injective
    rw [hx]
    ext j
    simp only [v, Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  have hUnitW (i : Fin (r + k)) : secondClass (y i) = bW i := by
    apply w.injective
    rw [hy]
    ext j
    simp only [w, Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  have hTb (i : Fin 2) :
      (Additive.ofMul (QuotientGroup.mk' (L.subgroupOf K) (z i.succ)) : T) = bT i := by
    apply bT.equivFun.injective
    have hq := congrArg Multiplicative.toAdd (hzProj i)
    change bT.equivFun (Additive.ofMul (QuotientGroup.mk' _ (z i.succ))) = Pi.single i 1 at hq
    rw [hq]
    ext j
    simp only [Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  have hPower (b : 𝔽₂) : ((e.symm (Multiplicative.ofAdd b)) : G) = (z 0 : G) ^ b.val := by
    rw [hz₀]
    exact equiv_involution_pow e hl b
  have hInvol : (z 0 : G) ^ 2 = 1 := by
    have he := chart.z0_square
    rw [hzT] at he
    exact he
  have hZnontriv : (z 0 : G) ≠ 1 := by
    intro he
    have he' : l = 1 := Subtype.ext (hz₀.symm.trans he)
    exact one_ne_zero (congrArg Multiplicative.toAdd
      (hl.symm.trans ((congrArg e he').trans e.map_one)))
  have hBA (i : Fin (2 + d)) (j : Fin 2) :
      C.baseAction i j = a (firstClass (x i)) j := by
    as_aux_lemma =>
      have he := chart.base_action_eq i j
      rw [hxT, hzT] at he
      have h' := hA (z j.succ) (x i) j (hTb j)
      rw [hPower] at h'
      have hrev : ⁅x i, (z j.succ : G)⁆ = (z 0 : G) ^ (a (firstClass (x i)) j).val := by
        rw [← commutatorElement_inv, ← h', involution_binaryPow_inv hInvol]
      exact binaryPow_injective hZnontriv (he.symm.trans hrev)
  have hBase (i : Fin (2 + d)) (j : Fin 2) : C.baseAction i j = if i.val = j.val then 1 else 0 := by
    rw [hBA, hUnitV]
    refine Fin.addCases (fun u => ?_) (fun u => ?_) i
    · rw [hVL]
      simp [Pi.single_apply, Fin.val_inj, eq_comm]
    · rw [hVR]
      have hne : 2 + u.val ≠ j.val := by have hj := j.isLt; omega
      simp [hne]
  have hLower (q : {q : Idx (r + k) // q.val.1 < q.val.2}) :
      C.lowerComm q = binaryAlternatingEntry p q.val.val.1.val q.val.val.2.val := by
    as_aux_lemma =>
      have hq := chart.lower_comm q
      rw [hyT, hzT] at hq
      have he := hB (y q.val.val.2) (y q.val.val.1)
      change B (secondClass (y q.val.val.2)) (secondClass (y q.val.val.1)) =
        (eR ⟨⁅y q.val.val.2, y q.val.val.1⁆, _⟩).toAdd at he
      let qL : L.subgroupOf R := ⟨⁅y q.val.val.2, y q.val.val.1⁆, hmem _ _⟩
      have hm : (subgroupOfEquivOfLe hLR qL : L) = e.symm (Multiplicative.ofAdd (C.lowerComm q)) :=
        Subtype.ext (hq.trans (hPower _).symm)
      have heq : (eR qL).toAdd = C.lowerComm q := by
        change (e (subgroupOfEquivOfLe hLR qL)).toAdd = _
        rw [hm, e.apply_symm_apply, toAdd_ofAdd]
      change B (secondClass (y q.val.val.2)) (secondClass (y q.val.val.1)) = (eR qL).toAdd at he
      rw [heq, hUnitW, hUnitW] at he
      have hsym : B (bW q.val.val.2) (bW q.val.val.1) = B (bW q.val.val.1) (bW q.val.val.2) := by
        rw [← hAlt.neg_eq (bW q.val.val.1) (bW q.val.val.2)]
        exact (show ∀ b : 𝔽₂, -b = b by decide) _
      rw [hsym, hωW] at he
      exact he.symm
  have hVmem (i : Fin (2 + d)) (hi : 2 ≤ i.val) : firstClass (x i) ∈ a.ker := by
    let j : Fin d := ⟨i.val - 2, by have := i.isLt; omega⟩
    have he : j.natAdd 2 = i := Fin.ext (by dsimp [j]; omega)
    rw [LinearMap.mem_ker, hUnitV, ← he, hVR]
  have hUpper (q : Idx (2 + d)) (j : Fin (r + k)) (hq : 2 ≤ q.val.1.val) (hj : j.val < 2 * p) :
      (C.coeff q).1 j = 0 := by
    as_aux_lemma =>
      have hq₂ : 2 ≤ q.val.2.val := hq.trans q.property
      have h₁ := (hAker _).mp (hVmem q.val.1 hq)
      have h₂ := (hAker _).mp (hVmem q.val.2 hq₂)
      let l' : Fin r := ⟨j.val, by omega⟩
      have hjL : l'.castAdd k = j := Fin.ext rfl
      have hRad (u : R) (hu : ∀ t : R, Commute (u : G) (t : G)) :
          w (secondClass u) j = 0 := by
        have he := (secondLayer_quotient_mem_ker_form_iff_commute eR B hmem hB u).mpr hu
        rw [← hjL]
        exact first_coordinates_zero_of_kernel bW bS hWS ⟨secondClass u, he⟩ l'
      by_cases hs : q.val.1 < q.val.2
      · rw [hCoeff q hs]
        apply hRad
        intro t
        exact (full_thirdLayer_action_upper_relators_centralize_secondLayer hL
          (x q.val.2) (x q.val.1) h₂ h₁ t).2.symm
      · have he : q.val.1 = q.val.2 := q.property.antisymm (le_of_not_gt hs)
        have hq' : q = ⟨(q.val.1, q.val.1), le_rfl⟩ := Subtype.ext (Prod.ext rfl he.symm)
        rw [hq', hDiag]
        apply hRad
        intro t
        exact (full_thirdLayer_action_upper_relators_centralize_secondLayer hL
          (x q.val.1) (x q.val.1) h₁ h₁ t).1.symm
  have hMixed (i : Fin (2 + d)) (j : Fin (r + k)) (a' : Fin 3) (hi : 2 ≤ i.val) (hj : 2 * p ≤ j.val) :
      C.action i j a' = if a'.val = 0 ∧ i.val - 2 = j.val - 2 * p ∧ i.val - 2 < s then 1 else 0 := by
    as_aux_lemma =>
      let i' : Fin d := ⟨i.val - 2, by have := i.isLt; omega⟩
      let j' : Fin k := ⟨j.val - r, by have := j.isLt; omega⟩
      have hi' : i'.natAdd 2 = i := Fin.ext (by dsimp [i']; omega)
      have hj' : j'.natAdd r = j := Fin.ext (by dsimp [j']; omega)
      have hxi : firstClass (x i) = (bH i' : V) := by rw [hUnitV, ← hi', hVH]
      have hyj : secondClass (y j) = (bS j' : W) := by rw [hUnitW, ← hj', hWS]
      have hr : secondClass (y j) ∈ B.ker := by rw [hyj]; exact (bS j').property
      have hq := ht (y j) (x i) hr (hVmem i hi)
      change ((e.symm (Multiplicative.ofAdd (t ⟨secondClass (y j), hr⟩
        ⟨firstClass (x i), hVmem i hi⟩))) : G) = _ at hq
      rw [show (⟨secondClass (y j), hr⟩ : B.ker) = bS j' from Subtype.ext hyj,
        show (⟨firstClass (x i), hVmem i hi⟩ : a.ker) = bH i' from Subtype.ext hxi, hPower] at hq
      let b := t (bS j') (bH i')
      have hq' : ⁅x i, (y j : G)⁆ = (z 0 : G) ^ b.val := by
        rw [← commutatorElement_inv, ← hq, involution_binaryPow_inv hInvol]
      have hC := chart.action_eq i j
      rw [hxT, hyT, hzT, hq'] at hC
      have hc : C.action i j = Fin.cons b 0 := by
        apply hzb.injective
        apply Subtype.ext
        change K.subtype (bitWord z (C.action i j)) = K.subtype (bitWord z (Fin.cons b 0))
        rw [map_bitWord_hom K.subtype, map_bitWord_hom K.subtype]
        change bitWord (fun j => (z j : G)) (C.action i j) = _
        rw [← hC, bitWord]
        change (z 0 : G) ^ b.val = bitWord (fun j => (z j.succ : G)) (0 : Fin 2 → 𝔽₂) * (z 0 : G) ^ b.val
        rw [bitWord_zero, one_mul]
      rw [hc]
      refine Fin.cases ?_ (fun j0 => ?_) a'
      · rw [hp, Fin.cons_zero, show b = t (bS j') (bH i') from rfl, hT]
        simp [i', j']
        rfl
      · simp
  have hp0 : p = 0 ↔ IsMulCommutative R := by
    rw [← hAbel]
    constructor
    · intro hp0
      have hr0 : r = 0 := by omega
      exact LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hr0)
    · intro hB0
      have hr0 : r = 0 := by simp [r, hB0]
      omega
  have hIndex : (center R).index = 2 ^ (2 * p) := by
    rw [hp]
    exact secondLayer_center_index_of_alternating_form eR B hmem hB
  have hZK (i : Fin 3) : chart.z i ∈ K := hzT ▸ (z i).property
  have hYR (i : Fin (r + k)) : chart.y i ∈ R := hyT ▸ (y i).property
  have hCode : Function.Injective (bitWord chart.z) := by
    intro u v h
    rw [hzT] at h
    apply hzb.injective
    apply Subtype.ext
    change K.subtype (bitWord z u) = K.subtype (bitWord z v)
    rw [map_bitWord_hom, map_bitWord_hom]
    exact h
  have hRankTwo : p = 1 → ∀ q : FullActionEightStrictPair (2 + d),
      (C.coeff q.val).2 1 = rankTwoEightStrictBit C q := by
    intro hp₁ q
    have hCentralizer (i : Fin (2 + d)) (hi : 2 ≤ i.val) :
        ∀ u ∈ K, Commute (chart.x i) u := by
      rw [hxT]
      exact (hAker _).mp (hVmem i hi)
    have hCoordinate (u v : W) : B u v =
        ∑ l : Fin (r + k), ∑ m : Fin (r + k), w u l * w v m * binaryAlternatingEntry p l.val m.val := by
      have hr (u : W) : (∑ l, w u l • bW l) = u := by
        simpa only [w, Module.Basis.equivFun_apply] using bW.sum_repr u
      calc
        _ = B (∑ l, w u l • bW l) (∑ m, w v m • bW m) := by rw [hr, hr]
        _ = _ := by
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
            hωW, Finset.mul_sum, mul_assoc]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => by ac_rfl))
    have hComm (a b : Idx (2 + d)) (ha : a.val.1 < a.val.2) (hb : b.val.1 < b.val.2) :
        ⁅⁅chart.x a.val.1, chart.x a.val.2⁆, ⁅chart.x b.val.1, chart.x b.val.2⁆⁆ =
          chart.z 0 ^ (eightStrictCorrection 1 C a b).val := by
      let u := secondCommutator (x a.val.1) (x a.val.2)
      let v := secondCommutator (x b.val.1) (x b.val.2)
      let t : L.subgroupOf R := ⟨⁅u, v⁆, hmem u v⟩
      have ht : (eR t).toAdd = B (secondClass u) (secondClass v) := (hB u v).symm
      have hbit : (eR t).toAdd = eightStrictCorrection 1 C a b := by
        rw [ht, hCoordinate, ← hp₁]
        have hau : w (secondClass u) = (C.coeff a).1 :=
          ((congrArg w (secondClass_of_reversed_commutator _ _)).trans (hCoeff a ha).symm)
        have hbv : w (secondClass v) = (C.coeff b).1 :=
          ((congrArg w (secondClass_of_reversed_commutator _ _)).trans (hCoeff b hb).symm)
        rw [hau, hbv]
        rfl
      have he : e.symm (Multiplicative.ofAdd (eR t).toAdd) = subgroupOfEquivOfLe hLR t := by
        change e.symm (Multiplicative.ofAdd (e (subgroupOfEquivOfLe hLR t)).toAdd) = _
        rw [ofAdd_toAdd, e.symm_apply_apply]
      have h := hPower (eR t).toAdd
      rw [he, hbit] at h
      rw [hxT, hzT]
      exact h
    exact rankTwoEightStrictBit_of_chart chart hL hYR hZK hCode hCentralizer hBase hComm q
  refine ⟨2 + d, r + k, p, s, ?_, by omega, by omega, by omega, by omega, hp0, hIndex, ?_⟩
  · dsimp [d, k]
    omega
  · exact ⟨C, chart, ⟨hBase, hLower, hUpper, hMixed⟩, hYR,
      fun i => exponentTwoLayer_le R (hZK i), hCode, hRankTwo⟩

/-- The normalized chart has the indicated lower center index. -/
theorem noncentralThirdLayerOrderEightFullAction_chart_cover_with_center_index (G : FiniteGrp.{0}) {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasNoncentralThirdLayerOrderEightFullAction G) :
    ∃ d k p s : ℕ, d + k + 3 = n ∧ 2 ≤ d ∧ 2 * p ≤ k ∧ s ≤ d - 2 ∧ s ≤ k - 2 * p ∧
      (p = 0 ↔ IsMulCommutative (SecondLayer G)) ∧
      (center (SecondLayer G)).index = 2 ^ (2 * p) ∧
      ∃ (c : NoncentralEightRelatorData d k) (g : NoncentralEightChart c G),
        FullActionNonabelianNoncentralEightRelators p s c ∧
        (∀ j, g.y j ∈ SecondLayer G) ∧ (∀ i, g.z i ∈ SecondLayer G) ∧
        Function.Injective (bitWord g.z) := by
  obtain ⟨d, k, p, s, hn, hd, hk, hs, hs', hzero, hi, c, T, hR, hy, hz, hZ, _⟩ :=
    noncentralThirdLayerOrderEightFullAction_chart_cover_with_rank_two_recovery G hG h
  exact ⟨d, k, p, s, hn, hd, hk, hs, hs', hzero, hi, c, T, hR, hy, hz, hZ⟩

/-- The full conjugation action yields the normalized relator chart. -/
theorem noncentralThirdLayerOrderEightFullAction_chart_cover (G : FiniteGrp.{0}) {n : ℕ}
    (hG : Nat.card G = 2 ^ n) (h : HasNoncentralThirdLayerOrderEightFullAction G) :
    ∃ d k p s : ℕ, d + k + 3 = n ∧ 2 ≤ d ∧ 2 * p ≤ k ∧ s ≤ d - 2 ∧ s ≤ k - 2 * p ∧
      (p = 0 ↔ IsMulCommutative (SecondLayer G)) ∧
      ∃ (c : NoncentralEightRelatorData d k) (g : NoncentralEightChart c G),
        FullActionNonabelianNoncentralEightRelators p s c ∧
        (∀ j, g.y j ∈ SecondLayer G) ∧ (∀ i, g.z i ∈ SecondLayer G) ∧
        Function.Injective (bitWord g.z) := by
  obtain ⟨d, k, p, s, hn, hd, hk, hs, hs', hzero, _, hchart⟩ :=
    noncentralThirdLayerOrderEightFullAction_chart_cover_with_center_index G hG h
  exact ⟨d, k, p, s, hn, hd, hk, hs, hs', hzero, hchart⟩

/-- The full-action order-eight profile with a nonabelian second layer. -/
def HasNoncentralThirdLayerOrderEightFullActionNonabelian (G : FiniteGrp.{0}) : Prop :=
  HasNoncentralThirdLayerOrderEightFullAction G ∧ ¬ IsMulCommutative (SecondLayer G)

/-- The nonabelian second-layer branch fits one term of the effective tail
with ten bits of extra saving. -/
theorem gWith_noncentralThirdLayerOrderEightFullActionNonabelian_le_effective (n : ℕ) (hn : 256 ≤ n) :
    (gWith HasNoncentralThirdLayerOrderEightFullActionNonabelian (2 ^ n) : ℝ) ≤
      (2 : ℝ) ^ (higmanExponent (n + 1) - n - 10) := by
  apply gWith_fullActionNonabelianNoncentralEightChartCover_le_effective n hn
  intro G hG h
  obtain ⟨d, k, p, s, hdk, hd, hk, hsd, hsk, hp₀, c, g, hc, _, _, _⟩ :=
    noncentralThirdLayerOrderEightFullAction_chart_cover G hG h.1
  have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr fun hp => h.2 (hp₀.mp hp)
  exact ⟨d, k, p, s, hdk, hd, hp, hk, hsd, hsk, c, hc, ⟨g⟩⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.noncentralThirdLayerOrderEightFullAction_chart_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.noncentralThirdLayerOrderEightFullAction_chart_cover

/-- info: 'Erdos1160.Higman.gWith_noncentralThirdLayerOrderEightFullActionNonabelian_le_effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_noncentralThirdLayerOrderEightFullActionNonabelian_le_effective
