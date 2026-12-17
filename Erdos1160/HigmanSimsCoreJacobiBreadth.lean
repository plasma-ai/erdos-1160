module

public import Erdos1160.HigmanSimsBreadthDefectLayers
import Erdos1160.HigmanSimsJacobiBreadthRank
import all Erdos1160.HigmanSimsCoreAdjointOne
import all Erdos1160.HigmanSimsRankOneMixedSpace

/-!
# The third Sims layer has bounded dimension at small second breadth
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman.SimsOuterProfile.Witness

local notation "𝔽₂" => ZMod 2

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {G : Type*}
  [Group G] [Finite G] [Group.IsNilpotent G]

/-- The actual second and third pivots supply the spanning hypotheses for
the Jacobi bound on the third layer. -/
theorem third_height_le_three_mul_choose_of_second_breadth (W : P.Witness G)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) : P.height 3 ≤ 3 * (P.breadth 2 + 1).choose 2 := by
  classical
  have h₂ := W.second_radix_one_of_binaryFirst h₁
  have h₃ := W.radix_one_of_binaryFirst h₁ (by decide : 1 ≤ 3)
  have hsize : P.height 3 = P.layout.layerSize 3 := by
    change (∑ j, P.radixExponent 3 j) = _
    simp [h₃]
  obtain ⟨D⟩ := W.nonempty_binaryLeadingData h₁ h₂
  let J := fun t => (W.nonempty_binaryScalarJacobiData D h₃ t).some
  let K := W.binaryCore D
  let M := (mixedJacobiAction J).comp K.subtype
  let core (i : Fin P.coreSize) : K := ⟨Pi.basisFun 𝔽₂ _ (P.sites.core i), by
    exact AddSubgroup.mem_map.mpr ⟨W.layerMark 1 (P.sites.core i),
      AddSubgroup.subset_closure (Set.mem_range_self i), D.first_mark _⟩⟩
  let δ (a b : K) := D.pairing a.val b.val
  have hD : Submodule.span 𝔽₂ (Set.range (fun p : K × K => δ p.1 p.2)) = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun 𝔽₂ (Fin (P.layout.layerSize 2))).span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply Submodule.subset_span
    exact ⟨(core (P.sites.a i), core (P.sites.b i)), D.pivot i⟩
  let e := Pi.basisFun 𝔽₂ (Fin (P.layout.layerSize 3))
  have hZ : (⨆ x, (M x).range) = ⊤ := by
    apply top_unique
    rw [← e.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    apply le_iSup (fun x => (M x).range) (core (P.sites.thirdSite i).2)
    refine ⟨Pi.basisFun 𝔽₂ _ (P.sites.thirdSite i).1, ?_⟩
    funext j
    change (J j).action (Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.thirdSite i).2))
      (Pi.basisFun 𝔽₂ _ (P.sites.thirdSite i).1) = e i j
    simpa only [e, Pi.basisFun_apply, Pi.single_apply] using mixedJacobi_pivot J i j
  have hJac (x a b : K) : M x (δ a b) ∈ (M a).range ⊔ (M b).range := by
    refine Submodule.mem_sup.mpr ⟨-M a (δ b x), Submodule.neg_mem _ ⟨δ b x, rfl⟩,
      -M b (δ x a), Submodule.neg_mem _ ⟨δ x a, rfl⟩, ?_⟩
    funext j
    change -(J j).action a.val (D.pairing b.val x.val) +
      -(J j).action b.val (D.pairing x.val a.val) = (J j).action x.val (D.pairing a.val b.val)
    linear_combination -(J j).jacobi a.val b.val x.val
  have h := finrank_le_three_mul_choose_of_jacobi_breadth M δ hD hZ hJac
    (W.core_adjoint_rank_le D J h₃)
  rw [hsize]
  simpa only [SimsBinaryLayer, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using h

end Erdos1160.Higman.SimsOuterProfile.Witness

namespace Erdos1160

open Higman

/-- No near-critical binary profile can belong to the fourth-height remainder. -/
theorem FourthHeightMiddleRankRemainder.not_nearCritical {m d c : ℕ}
    {P : SimsOuterProfile m d c} {G : FiniteGrp.{0}} [Group.IsNilpotent G]
    (h : FourthHeightMiddleRankRemainder m G) (W : P.Witness G) (S : SimsPrescribedFirstSecond G)
    (hcore : P.coreSize = S.flag.length) (hcard : Nat.card G = 2 ^ m) (hc : 3 ≤ c) (hcm : c ≤ m)
    (h₁ : ∀ j, P.radixExponent 1 j = 1) (hz : 1048576 ≤ m - d)
    (hlo : 199 * (m - d) ≤ 100 * d) (hhi : 10 * d ≤ 21 * (m - d)) : False := by
  obtain ⟨hs, _⟩ := h.nearCritical_height W S hcore hcard hc hcm h₁ hz hlo hhi
  change m - d < 4 * P.coreSize * (P.coreSize + 1) at hs
  have hcoreMin : 96 ≤ P.coreSize := by
    by_contra! he
    have hb := Nat.mul_le_mul (show 4 * P.coreSize ≤ 380 by omega)
      (show P.coreSize + 1 ≤ 96 by omega)
    omega
  obtain ⟨hc₄, _, _, hcases⟩ := h.nearCritical_layers W S hcore hcard hc hcm h₁ hz hlo hhi
  have hUpper := W.third_height_le_three_mul_choose_of_second_breadth h₁
  rcases hcases with ⟨_, hb, _, hh, _⟩ | ⟨_, hb, hh⟩
  · rw [hb] at hUpper
    have h₉ : P.height 3 ≤ 9 := hUpper.trans (by decide)
    omega
  · have hh₂ := hh 2 (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    change 5 * P.coreSize * P.breadth 2 < 5 * P.height 3 + 2 * P.coreSize at hh₂
    rcases hb with ⟨hb, _⟩ | ⟨hb, _⟩ | ⟨hb, _⟩ <;> rw [hb] at hUpper hh₂ <;>
      have h₁₈ : P.height 3 ≤ 18 := hUpper.trans (by decide) <;> omega

end Erdos1160
