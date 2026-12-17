module

public import Erdos1160.HigmanSimsJacobiRankProfile
import Erdos1160.HigmanBinaryRankOneFactor
import Erdos1160.HigmanSimsDefectExactPivotGeneration
import Erdos1160.HigmanSimsAllOrdinaryGeneration
import Erdos1160.HigmanSimsOrdinaryRowRead
import Erdos1160.HigmanSimsRightOrdinaryBracketSkew
import Erdos1160.HigmanSimsTransportedLeadingBrackets

meta import Lean.Elab.Tactic.Omega

/-!
# A rank-one scalar action bounds the fourth ordinary layer
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem exists_binaryFunctional_one {U : Type*} [AddCommGroup U] [Module 𝔽₂ U]
    (f : U →ₗ[𝔽₂] 𝔽₂) (h : f ≠ 0) : ∃ u, f u = 1 := by
  by_contra! hn
  exact h (LinearMap.ext fun u => ((show ∀ a : 𝔽₂, a = 0 ∨ a = 1 by decide) (f u)).resolve_right (hn u))

/-- The weight-(1,1,2) Jacobi relation kills the alternating second-layer
bracket and makes the next first-layer action factor through one functional. -/
theorem simsRankOneFourth_factor {V B A : Type*}
    [AddCommGroup V] [Module 𝔽₂ V] [AddCommGroup B] [Module 𝔽₂ B]
    [AddCommGroup A] [Module 𝔽₂ A]
    (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] B) (Θ : V →ₗ[𝔽₂] B →ₗ[𝔽₂] 𝔽₂)
    (C : B →ₗ[𝔽₂] B →ₗ[𝔽₂] A) (τ : V →ₗ[𝔽₂] A)
    (hspan : Submodule.span 𝔽₂ {w | ∃ x y, β x y = w} = ⊤)
    (hr : Module.finrank 𝔽₂ Θ.range = 1) (halt : ∀ w, C w w = 0)
    (hj : ∀ x y w, C (β x y) w - Θ y w • τ x + Θ x w • τ y = 0) :
    C = 0 ∧ ∃ (α : V →ₗ[𝔽₂] 𝔽₂) (v : A), α.smulRight v = τ := by
  obtain ⟨α, f, hα, hfne, hΘ⟩ := exists_binary_rankOne_factors Θ hr
  have hf (x w) : Θ x w = α x * f w := (LinearMap.congr_fun (LinearMap.congr_fun hΘ x) w).symm
  obtain ⟨e, he⟩ := exists_binaryFunctional_one α hα
  obtain ⟨u, hu⟩ := exists_binaryFunctional_one f hfne
  have hker (w : B) (hw : f w = 0) (b : B) : C b w = 0 := by
    have h : C.flip w = 0 := by
      apply LinearMap.ext_on hspan
      rintro _ ⟨x, y, rfl⟩
      simpa [hf, hw] using hj x y w
    exact LinearMap.congr_fun h b
  have hanti (b w : B) : C b w + C w b = 0 := by
    simpa [map_add, LinearMap.add_apply, halt, add_assoc] using halt (w + b)
  have hC : C = 0 := by
    apply LinearMap.ext
    intro b
    apply LinearMap.ext
    intro w
    have hr' (z : B) : f (z - f z • u) = 0 := by simp [hu]
    have hleft := hanti (b - f b • u) u
    rw [hker _ (hr' b) u, add_zero] at hleft
    have hbu : C b u = 0 := by
      simpa [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, halt] using hleft
    have hbw := hker _ (hr' w) b
    simpa [map_sub, map_smul, hbu] using hbw
  refine ⟨hC, α, τ e, ?_⟩
  apply LinearMap.ext
  intro x
  have hx : α (x - α x • e) = 0 := by simp [he]
  have h := hj (x - α x • e) e u
  have hz : τ (x - α x • e) = 0 := by simpa only [hC, LinearMap.zero_apply, hf, hx, he, hu,
    mul_one, one_smul, zero_smul, add_zero, zero_sub, neg_eq_zero] using h
  change α x • τ e = τ x
  exact (sub_eq_zero.mp (by simpa only [map_sub, map_smul] using hz)).symm

attribute [local instance] simsReadLayerCommGroup
open scoped commutatorElement

variable {m d c : ℕ} {P : SimsOuterProfile m d c}
variable {G : Type*} [Group G] [Finite G] [Group.IsNilpotent G]

omit [Finite G] [Group.IsNilpotent G] in
private theorem simsRightHomogeneousBracket_self {i : ℕ} (hi : 0 < i) (x : SimsReadAddLayer G i) :
    simsRightHomogeneousBracket G i i x x = 0 := by
  obtain ⟨u, hu⟩ := simsWeightStripMap_surjective G i (i + 1) x.toMul
  have hx : Additive.ofMul (simsWeightStripMap G i (i + 1) u) = x := congrArg Additive.ofMul hu
  rw [← hx, simsRightHomogeneousBracket_actual hi hi u u]
  have he : (⟨⁅(u : G), (u : G)⁆, simsWeightCommutator_mem hi hi
      le_rfl u.property u.property⟩ : simsWeightSubgroup G (i + i)) = 1 := by
    apply Subtype.ext
    simp
  rw [he, map_one]
  rfl

namespace SimsOuterProfile.Witness

variable {W : P.Witness G} {D : W.BinaryLeadingData} {t : Fin (P.layout.layerSize 3)}

private theorem BinaryScalarJacobiData.exists_actualSingleton (J : W.BinaryScalarJacobiData D t)
    (h₃ : ∀ j, P.radixExponent 3 j = 1) (hsize : P.layout.layerSize 3 = 1) :
    ∃ e : SimsReadAddLayer G 3 ≃+ 𝔽₂,
      ∀ x y, e (simsRightHomogeneousBracket G 2 1 x y) = J.action (D.first y) (D.second x) := by
  obtain ⟨J', E, hE⟩ := W.exists_actualBinaryScalarJacobiData D h₃ t
  have heq : J.action = J'.action := by
    apply (Pi.basisFun 𝔽₂ _).ext
    intro q
    apply (Pi.basisFun 𝔽₂ _).ext
    intro p
    exact ZMod.val_injective 2 ((J.entry p q).trans (J'.entry p q).symm)
  let ev : SimsBinaryLayer P 3 ≃+ 𝔽₂ :=
    { toFun := fun v => v t
      invFun := fun a _ => a
      left_inv := fun v => funext fun j => congrArg v (Fin.ext (by have := j.isLt; have := t.isLt; omega))
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact ⟨E.trans ev, fun x y => (hE x y).symm.trans (by rw [heq])⟩

/-- A singleton binary third layer with a rank-one scalar action has at
most one bit in the fourth ordinary layer. -/
theorem BinaryScalarJacobiData.fourth_height_le_one (J : W.BinaryScalarJacobiData D t)
    (h₃ : ∀ j, P.radixExponent 3 j = 1) (hsize : P.layout.layerSize 3 = 1)
    (hr : Module.finrank 𝔽₂ J.action.range = 1) : P.height 4 ≤ 1 := by
  classical
  obtain ⟨e, haction⟩ := J.exists_actualSingleton h₃ hsize
  let A := SimsReadAddLayer G 4
  have hgen := (W.chart.actual.coreBracket_generates_of_secondMarks P.sites.mark P.sites.weight_mark
    P.sites.a P.sites.b (fun j => W.chart.eq_mark_of_bracket_eq_single
      (P.sites.mark.strictMono (P.sites.lt j)) (W.second j))).2 3 (by decide)
  have htwo₁ (x : SimsReadAddLayer G 1) : (2 : ℕ) • x = 0 := by
    apply D.first.injective
    rw [map_nsmul, map_zero]
    ext i
    simp [Pi.smul_apply, nsmul_eq_mul, show (2 : 𝔽₂) = 0 by decide]
  have htwo : (2 : ℕ) • AddMonoidHom.id A = 0 := by
    apply AddMonoidHom.eq_of_eqOn_dense hgen
    rintro _ ⟨x, y, _, rfl⟩
    change (2 : ℕ) • simsRightHomogeneousBracket G 3 1 x y = 0
    rw [← map_nsmul, htwo₁, map_zero]
  let : Module 𝔽₂ A := AddCommGroup.zmodModule fun x => DFunLike.congr_fun htwo x
  let op₂ := simsTransportBracket D.second D.second (AddEquiv.refl A) (simsRightHomogeneousBracket G 2 2)
  let C := (((AddMonoidHom.toZModLinearMapEquiv 2).toAddMonoidHom).comp op₂).toZModLinearMap 2
  let op₃ := simsTransportBracket e D.first (AddEquiv.refl A) (simsRightHomogeneousBracket G 3 1)
  let T := (((AddMonoidHom.toZModLinearMapEquiv 2).toAddMonoidHom).comp op₃).toZModLinearMap 2
  let τ := T 1
  have hC (w w' : SimsReadAddLayer G 2) :
      C (D.second w) (D.second w') = simsRightHomogeneousBracket G 2 2 w w' := by
    change simsRightHomogeneousBracket G 2 2 (D.second.symm (D.second w)) (D.second.symm (D.second w')) = _
    rw [D.second.symm_apply_apply, D.second.symm_apply_apply]
  have hT (z : SimsReadAddLayer G 3) (x : SimsReadAddLayer G 1) :
      simsRightHomogeneousBracket G 3 1 z x = e z • τ (D.first x) := by
    calc
      _ = T (e z) (D.first x) := by
        change _ = simsRightHomogeneousBracket G 3 1 (e.symm (e z)) (D.first.symm (D.first x))
        rw [e.symm_apply_apply, D.first.symm_apply_apply]
      _ = T ((e z) • (1 : 𝔽₂)) (D.first x) := by simp
      _ = _ := by rw [map_smul]; rfl
  have hspan : Submodule.span 𝔽₂ {w | ∃ x y, D.pairing x y = w} = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun 𝔽₂ (Fin (P.layout.layerSize 2))).span_eq]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨_, _, D.pivot i⟩
  have halt (w : SimsBinaryLayer P 2) : C w w = 0 := by
    obtain ⟨w, rfl⟩ := D.second.surjective w
    rw [hC, simsRightHomogeneousBracket_self (by decide : 0 < 2)]
  have hj (x y : SimsBinaryLayer P 1) (w : SimsBinaryLayer P 2) :
      C (D.pairing x y) w - J.action y w • τ x + J.action x w • τ y = 0 := by
    obtain ⟨x, rfl⟩ := D.first.surjective x
    obtain ⟨y, rfl⟩ := D.first.surjective y
    obtain ⟨w, rfl⟩ := D.second.surjective w
    have h := simsRightHomogeneousBracket_jacobi (by decide : 0 < 1) (by decide : 0 < 1) (by decide : 0 < 2) x y w
    change simsRightHomogeneousBracket G 2 2 (simsRightHomogeneousBracket G 1 1 x y) w +
      simsRightHomogeneousBracket G 3 1 (simsRightHomogeneousBracket G 1 2 y w) x +
      simsRightHomogeneousBracket G 3 1 (simsRightHomogeneousBracket G 2 1 w x) y = 0 at h
    have hskew : simsRightHomogeneousBracket G 1 2 y w = -simsRightHomogeneousBracket G 2 1 w y :=
      simsRightHomogeneousBracket_skew G 1 2 y w
    rw [hskew, map_neg, AddMonoidHom.neg_apply, hT, hT, haction, haction] at h
    simpa only [D.actual, hC, sub_eq_add_neg] using h
  obtain ⟨_, α, v, hτ⟩ := simsRankOneFourth_factor D.pairing J.action C τ hspan hr halt hj
  let g : 𝔽₂ →ₗ[𝔽₂] A := (LinearMap.id : 𝔽₂ →ₗ[𝔽₂] 𝔽₂).smulRight v
  have hle : ⊤ ≤ g.range.toAddSubgroup := by
    rw [← hgen, AddSubgroup.closure_le]
    rintro _ ⟨z, x, _, rfl⟩
    refine ⟨e z * α (D.first x), ?_⟩
    rw [hT, ← hτ]
    exact mul_smul _ _ _
  have hsurj : Function.Surjective g := fun y => hle (AddSubgroup.mem_top y)
  have hcard := Nat.card_le_card_of_surjective g hsurj
  rw [Nat.card_zmod] at hcard
  have ha := W.chart.actual.card_homogeneousLayer_eq_two_pow (by decide : 0 < 4)
  change Nat.card A = _ at ha
  rw [W.radix] at ha
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
  exact ha.symm.trans_le hcard

/-- A realized rank-one scalar profile cannot have fourth-layer height above one. -/
theorem HasScalarJacobiRank.fourth_height_le_one (h : W.HasScalarJacobiRank 1)
    (h₃ : ∀ j, P.radixExponent 3 j = 1) (hsize : P.layout.layerSize 3 = 1) : P.height 4 ≤ 1 := by
  obtain ⟨D, t, J, hr⟩ := h
  exact J.fourth_height_le_one h₃ hsize hr

/-- A singleton third layer followed by a larger fourth layer has an
actual scalar action of rank at least two. -/
theorem exists_hasScalarJacobiRank_of_fourthHeight_gt_one (W : P.Witness G)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1)
    (h₃ : ∀ j, P.radixExponent 3 j = 1) (hsize : P.layout.layerSize 3 = 1)
    (h₄ : 1 < P.height 4) :
    ∃ a ∈ Finset.Icc 2 (min (P.layout.layerSize 1) (P.layout.layerSize 2)), W.HasScalarJacobiRank a := by
  obtain ⟨a, ha, hW⟩ := W.exists_hasScalarJacobiRank h₁ h₂ h₃ hsize
  have hne : a ≠ 1 := by
    rintro rfl
    exact (not_le_of_gt h₄) (hW.fourth_height_le_one h₃ hsize)
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp ha
  exact ⟨a, Finset.mem_Icc.mpr ⟨by omega, hhi⟩, hW⟩

end SimsOuterProfile.Witness

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.simsRankOneFourth_factor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.simsRankOneFourth_factor

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.BinaryScalarJacobiData.fourth_height_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.BinaryScalarJacobiData.fourth_height_le_one

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.HasScalarJacobiRank.fourth_height_le_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.HasScalarJacobiRank.fourth_height_le_one
