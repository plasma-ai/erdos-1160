module

public import Erdos1160.HigmanSimsRankOneFourth
import all Erdos1160.HigmanSimsRankOneFourth
import Erdos1160.HigmanBinaryRankOnePencil
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# The fourth ordinary factor below a singleton third factor
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

/-- The next action has rank at most the scalar mixed rank when its central
bracket and the alternating second bracket satisfy the degree-four Jacobi law. -/
theorem simsFourth_rank_le_scalar {V B A : Type*} [AddCommGroup V] [Module 𝔽₂ V]
    [AddCommGroup B] [Module 𝔽₂ B] [AddCommGroup A] [Module 𝔽₂ A]
    [FiniteDimensional 𝔽₂ V] [FiniteDimensional 𝔽₂ B]
    (β : V →ₗ[𝔽₂] V →ₗ[𝔽₂] B) (Θ : V →ₗ[𝔽₂] B →ₗ[𝔽₂] 𝔽₂)
    (C : B →ₗ[𝔽₂] B →ₗ[𝔽₂] A) (τ : V →ₗ[𝔽₂] A)
    (hspan : Submodule.span 𝔽₂ {w | ∃ x y, β x y = w} = ⊤)
    (hne : Θ ≠ 0) (halt : ∀ w, C w w = 0)
    (hj : ∀ x y w, C (β x y) w - Θ y w • τ x + Θ x w • τ y = 0) :
    Module.finrank 𝔽₂ τ.range ≤ Module.finrank 𝔽₂ Θ.range := by
  classical
  obtain ⟨e, he⟩ : ∃ e, Θ e ≠ 0 := by
    by_contra! h
    exact hne (LinearMap.ext h)
  obtain ⟨u, hu⟩ := exists_binary_evaluation_one (Θ e) he
  let F := C.flip u + (Θ e).smulRight (τ e)
  have hF (w : B) : F w = C w u + Θ e w • τ e := rfl
  have hker : Θ.flip.ker ≤ F.ker := by
    intro w hw
    have hz (x : V) : Θ x w = 0 := LinearMap.congr_fun (LinearMap.mem_ker.mp hw) x
    have heq : C.flip w = 0 := by
      apply LinearMap.ext_on hspan
      rintro _ ⟨x, y, rfl⟩
      simpa only [hz, zero_smul, sub_zero, add_zero, LinearMap.flip_apply, LinearMap.zero_apply]
        using hj x y w
    have huw : C u w = 0 := LinearMap.congr_fun heq u
    have hwu : C w u = 0 := by
      simpa only [map_add, LinearMap.add_apply, halt, huw, add_zero, zero_add] using halt (w+u)
    change F w = 0
    simp only [hF, hwu, hz, zero_smul, add_zero]
  have heF : τ e ∈ F.range := ⟨u, by rw [hF, halt, hu, one_smul, zero_add]⟩
  have hwF (w : B) : C w u ∈ F.range := by
    have h := F.range.sub_mem (LinearMap.mem_range_self F w) (F.range.smul_mem (Θ e w) heF)
    simpa only [hF, add_sub_cancel_right] using h
  have hτ : τ.range ≤ F.range := by
    rintro _ ⟨y, rfl⟩
    have h := hj y e u
    rw [hu, one_smul] at h
    have hy : τ y = C (β y e) u + Θ y u • τ e := by
      apply sub_eq_zero.mp
      calc
        _ = -(C (β y e) u - τ y + Θ y u • τ e) := by abel
        _ = 0 := by rw [h, neg_zero]
    rw [hy]
    exact F.range.add_mem (hwF _) (F.range.smul_mem _ heF)
  have hle : Module.finrank 𝔽₂ F.range ≤ Module.finrank 𝔽₂ Θ.flip.range := by
    have h₁ := F.finrank_range_add_finrank_ker
    have h₂ := Θ.flip.finrank_range_add_finrank_ker
    have h₃ := Submodule.finrank_mono hker
    omega
  have hdual : Θ.flip.range ≤ Θ.dualMap.range := by
    rintro _ ⟨w, rfl⟩
    exact ⟨Module.Dual.eval 𝔽₂ B w, rfl⟩
  exact (Submodule.finrank_mono hτ).trans (hle.trans
    ((Submodule.finrank_mono hdual).trans_eq Θ.finrank_range_dualMap_eq_finrank_range))

attribute [local instance] simsReadLayerCommGroup

namespace SimsOuterProfile.Witness

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {G : Type*}
  [Group G] [Finite G] [Group.IsNilpotent G]
  {W : P.Witness G} {D : W.BinaryLeadingData} {t : Fin (P.layout.layerSize 3)}

/-- The scalar rank of a singleton third ordinary layer bounds the entire
fourth ordinary height. -/
theorem BinaryScalarJacobiData.fourth_height_le_rank (J : W.BinaryScalarJacobiData D t)
    (h₃ : ∀ j, P.radixExponent 3 j = 1) (hsize : P.layout.layerSize 3 = 1) :
    P.height 4 ≤ Module.finrank 𝔽₂ J.action.range := by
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
  have hrank := simsFourth_rank_le_scalar D.pairing J.action C τ hspan J.nonzero halt hj
  have hle : ⊤ ≤ τ.range.toAddSubgroup := by
    rw [← hgen, AddSubgroup.closure_le]
    rintro _ ⟨z, x, _, rfl⟩
    rw [hT]
    exact τ.range.smul_mem _ (LinearMap.mem_range_self τ _)
  have htop : τ.range = ⊤ := LinearMap.range_eq_top.mpr fun y => hle (AddSubgroup.mem_top y)
  rw [htop, finrank_top] at hrank
  have ha := W.chart.actual.card_homogeneousLayer_eq_two_pow (by decide : 0 < 4)
  change Nat.card A = _ at ha
  rw [W.radix, Module.natCard_eq_pow_finrank (K := 𝔽₂), Nat.card_zmod] at ha
  have hdim : Module.finrank 𝔽₂ A = P.height 4 := Nat.pow_right_injective Nat.prime_two.one_lt ha
  exact hdim ▸ hrank

/-- In the singleton third-layer rank union only ranks at least the fourth
height can occur. -/
theorem HasScalarJacobiRank.fourth_height_le_rank {a : ℕ} (h : W.HasScalarJacobiRank a)
    (h₃ : ∀ j, P.radixExponent 3 j = 1) (hsize : P.layout.layerSize 3 = 1) : P.height 4 ≤ a := by
  obtain ⟨D, t, J, hr⟩ := h
  exact (J.fourth_height_le_rank h₃ hsize).trans_eq hr

end SimsOuterProfile.Witness

/-- At a fixed singleton third profile the complete class union starts at
the fourth height, or at one for a terminal third layer. -/
theorem gWith_simsFourthHeightJacobiOuterProfile_le {m d c : ℕ} {P : SimsOuterProfile m d c}
    {R : Type*} [Group R] [Finite R] (V : P.Witness R)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (h₂ : ∀ j, P.radixExponent 2 j = 1)
    (h₃ : ∀ j, P.radixExponent 3 j = 1) (hsize : P.layout.layerSize 3 = 1) :
    gWith (fun G => Nonempty (P.Witness G)) (2^m) ≤
      ∑ a ∈ Finset.Icc (max 1 (P.height 4)) (min d (P.layout.layerSize 2)),
        2 ^ (simsPowerArrayExponent P.layout P.radixExponent c + V.jacobiBracketExponent a) := by
  classical
  let ranks := Finset.Icc (max 1 (P.height 4)) (min d (P.layout.layerSize 2))
  let F (i : ↥ranks) (G : FiniteGrp.{0}) := ∃ W : P.Witness G, W.HasScalarJacobiRank i.val
  let cost (a : ℕ) := 2 ^ (simsPowerArrayExponent P.layout P.radixExponent c + V.jacobiBracketExponent a)
  calc
    _ ≤ ∑ i : ↥ranks, gWith (F i) (2 ^ m) := by
      apply gWith_le_sum_of_order_cover
      rintro G hG ⟨W⟩
      let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
      obtain ⟨a, ha, hW⟩ := W.exists_hasScalarJacobiRank h₁ h₂ h₃ hsize
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp ha
      rw [P.2.1.property] at hhi
      exact ⟨⟨a, Finset.mem_Icc.mpr ⟨max_le hlo (hW.fourth_height_le_rank h₃ hsize), hhi⟩⟩, W, hW⟩
    _ ≤ ∑ i : ↥ranks, cost i.val := Finset.sum_le_sum fun i _ =>
      gWith_simsJacobiRankOuterProfile_le V i.val h₂ hsize
    _ = _ := ranks.sum_attach cost

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.HasScalarJacobiRank.fourth_height_le_rank' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.HasScalarJacobiRank.fourth_height_le_rank
