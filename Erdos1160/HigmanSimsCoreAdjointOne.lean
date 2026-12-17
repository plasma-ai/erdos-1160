module

public import Erdos1160.HigmanBinaryAdjointOne
public import Erdos1160.HigmanSimsSecondRadix
import all Erdos1160.HigmanSimsBinaryPowerRows
import all Erdos1160.HigmanSimsRankOneMixedSpace
import Erdos1160.HigmanSimsBinarySquareRelation

/-!
# Breadth one at the second weight bounds the whole third ordinary factor
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman.SimsOuterProfile.Witness

local notation "𝔽₂" => ZMod 2
attribute [local instance] simsReadLayerCommGroup

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {G : Type*}
  [Group G] [Finite G] [Group.IsNilpotent G] (W : P.Witness G)

private noncomputable abbrev binaryCore (D : W.BinaryLeadingData) : Submodule 𝔽₂ (SimsBinaryLayer P 1) :=
  AddSubgroup.toZModSubmodule 2 ((P.sites.markedCore W.chart.actual).map D.first.toAddMonoidHom)

/-- On the marked core the profile breadth bounds each vector-valued mixed adjoint. -/
private theorem core_adjoint_rank_le (D : W.BinaryLeadingData) (J : ∀ t, W.BinaryScalarJacobiData D t)
    (h₃ : ∀ j, P.radixExponent 3 j = 1) (x : W.binaryCore D) :
    Module.finrank 𝔽₂ ((mixedJacobiAction J) x.val).range ≤ P.breadth 2 := by
  classical
  obtain ⟨v, hv, hx⟩ := AddSubgroup.mem_map.mp
    (show x.val ∈ (P.sites.markedCore W.chart.actual).map D.first.toAddMonoidHom from x.property)
  change D.first v = x.val at hx
  rw [← hx]
  obtain ⟨E, hE⟩ := W.exists_binaryLayerCoordinates 2 h₃
  let f := (mixedJacobiAction J) (D.first v)
  let g := simsRightHomogeneousBracket G 1 2 v
  have hactual (w : SimsReadAddLayer G 2) : f (D.second w) = -E (g w) := by
    have hsk : simsRightHomogeneousBracket G 2 1 w v = -g w :=
      simsRightHomogeneousBracket_skew G 2 1 w v
    funext t
    change (J t).action (D.first v) (D.second w) = (-E (g w)) t
    rw [W.scalar_action_actual D J E hE, hsk, map_neg]
  let lift (y : f.range) : g.range := ⟨-E.symm y.val, by
    obtain ⟨w, hw⟩ := y.property
    obtain ⟨w, rfl⟩ := D.second.surjective w
    refine ⟨w, ?_⟩
    rw [← hw, hactual, map_neg, E.symm_apply_apply, neg_neg]⟩
  have hi : Function.Injective lift := by
    intro a b h
    exact Subtype.ext (E.symm.injective (neg_injective (congrArg Subtype.val h)))
  have hcard := Nat.card_le_card_of_injective lift hi
  obtain ⟨v₀, hmax⟩ := exists_simsReferenceMaxAdjoint (P.sites.markedCore W.chart.actual) 2
  have horder := simsMaxAdjointOrder_eq_of_max _ _ v₀ hmax
  have hpow := (P.sites.breadth_spec W.chart.actual (by decide : 0 < 2)).2
  rw [W.breadth 2 (by decide)] at hpow
  have hg : Nat.card g.range ≤ 2^(P.breadth 2) := (hmax ⟨v, hv⟩).trans_eq (horder.symm.trans hpow)
  have h := hcard.trans hg
  rw [Module.natCard_eq_pow_finrank (K := 𝔽₂), Nat.card_zmod] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp h

include W in
/-- If every core adjoint at weight two has at most two values, the third
ordinary layer has height at most one, regardless of the chart cutoff. -/
theorem third_height_le_one_of_second_breadth (h₁ : ∀ j, P.radixExponent 1 j = 1)
    (hb : P.breadth 2 ≤ 1) : P.height 3 ≤ 1 := by
  classical
  have h₂ := W.second_radix_one_of_binaryFirst h₁
  have h₃ := W.radix_one_of_binaryFirst h₁ (by decide : 1 ≤ 3)
  have hsize : P.height 3 = P.layout.layerSize 3 := by
    change (∑ j, P.radixExponent 3 j) = _
    simp [h₃]
  rw [hsize]
  by_contra! ht
  obtain ⟨D⟩ := W.nonempty_binaryLeadingData h₁ h₂
  let J := fun t => (W.nonempty_binaryScalarJacobiData D h₃ t).some
  let K := W.binaryCore D
  let M := (mixedJacobiAction J).comp K.subtype
  let core (i : Fin P.coreSize) : K := ⟨Pi.basisFun 𝔽₂ _ (P.sites.core i), by
    apply AddSubgroup.mem_map.mpr
    exact ⟨W.layerMark 1 (P.sites.core i), AddSubgroup.subset_closure (Set.mem_range_self i), D.first_mark _⟩⟩
  let x (i : Fin (P.layout.layerSize 3)) := core (P.sites.thirdSite i).2
  let w (i : Fin (P.layout.layerSize 3)) := Pi.basisFun 𝔽₂ _ (P.sites.thirdSite i).1
  let e := Pi.basisFun 𝔽₂ (Fin (P.layout.layerSize 3))
  have hp (i : Fin (P.layout.layerSize 3)) : M (x i) (w i) = e i := by
    funext j
    change (J j).action (Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.thirdSite i).2))
      (Pi.basisFun 𝔽₂ _ (P.sites.thirdSite i).1) = e i j
    simpa only [e, Pi.basisFun_apply, Pi.single_apply] using mixedJacobi_pivot J i j
  let i : Fin (P.layout.layerSize 3) := ⟨0, by omega⟩
  let j : Fin (P.layout.layerSize 3) := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have hei : e i ≠ 0 := e.ne_zero i
  have hej : e j ≠ 0 := e.ne_zero j
  have heij : e i ≠ e j := fun he => hij (e.injective he)
  have hn : M (x i) ≠ 0 := fun h => hei (by simp only [← hp i, h, LinearMap.zero_apply])
  rcases binary_low_adjoint_factor M (fun y => (W.core_adjoint_rank_le D J h₃ y).trans hb)
      ⟨x i, hn⟩ with ⟨b, A, hbn, hfac⟩ | ⟨v, hv⟩
  · have hA (k : Fin (P.layout.layerSize 3)) : A (x k) = e k := by
      have h := (hfac (x k) (w k)).symm.trans (hp k)
      have h1 : b (w k) = 1 := by
        apply ((show ∀ a : 𝔽₂, a = 0 ∨ a = 1 by decide) _).resolve_left
        intro h0
        exact e.ne_zero k (by simpa only [h0, zero_smul] using h.symm)
      simpa only [h1, one_smul] using h
    let D' := (D.pairing.comp K.subtype).compl₂ K.subtype
    obtain ⟨S, ρ, hsq, hd⟩ := W.exists_binarySquareRelation D J h₃
    have hsym (u v : K) : D' u v = D' v u := by
      funext k
      have h := congrFun (D.alternating (u.val + v.val)) k
      simp only [map_add, LinearMap.add_apply, D.alternating, Pi.add_apply, Pi.zero_apply,
        zero_add, add_zero] at h
      change D.pairing u.val v.val k = D.pairing v.val u.val k
      have htwo : (2 : 𝔽₂) = 0 := by decide
      linear_combination h - D.pairing v.val u.val k * htwo
    have hdiag (u : K) : b (S u.val) • A u = 0 := by
      rw [← hfac]
      funext k
      exact hd u.val k
    have hrel (u v : K) : ρ (D' u v) = b (S u.val) • A v + b (D' u v) • A u := by
      rw [← hfac, ← hfac]
      funext k
      exact hsq u.val v.val k
    have hz := binary_pairing_zero_of_square_factor D' A b (fun u : K => S u.val) ρ hsym hdiag hrel
      (u := x i) (v := x j) (by rwa [hA]) (by rwa [hA]) (by rwa [hA, hA])
    apply hbn
    apply (Pi.basisFun 𝔽₂ _).ext
    intro k
    have h := hz (core (P.sites.a k)) (core (P.sites.b k))
    change b (D.pairing (Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.a k)))
      (Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.b k)))) = 0 at h
    simpa only [D.pivot, LinearMap.zero_apply] using h
  · have he (k : Fin (P.layout.layerSize 3)) : e k = v := by
      have h := hv (x k) (w k)
      rw [hp] at h
      exact h.resolve_left (e.ne_zero k)
    exact heij ((he i).trans (he j).symm)

end Erdos1160.Higman.SimsOuterProfile.Witness

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.third_height_le_one_of_second_breadth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.third_height_le_one_of_second_breadth
