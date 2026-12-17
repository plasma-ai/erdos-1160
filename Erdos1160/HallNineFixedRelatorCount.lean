module

public import Erdos1160.Order1152SemidirectCoreCount
public import Erdos1160.SemidirectFixedRelatorCount
import all Erdos1160.Order1152SemidirectCoreCount
import all Erdos1160.SemidirectOddActionCover
import Erdos1160.OrderNineBinaryCommonFixed
import Erdos1160.SemidirectGeneratorLifts
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

open SemidirectProduct Finset

namespace Erdos1160

/-- For a faithful Hall subgroup of order nine, each triangular complement relation contributes one common fixed point. -/
theorem hall_nine_semidirect_core_le_fixed_relators
    (N H T I : Type) [Group N] [Finite N] [Group H] [Finite H] [Group T] [Finite T] [Finite I]
    [Fact (Nat.Prime 3)] (φ : T →* MulAut H) (z : I → T) (hz : Subgroup.closure (Set.range z) = ⊤)
    {a n u B D C : ℕ} (hN : Nat.card N = 2 ^ n) (hH : Nat.card H = 9) (hT : IsPGroup 2 T)
    (hTcard : Nat.card T = 2 ^ u) (hsize : Nat.card N * Nat.card (H ⋊[φ] T) = 2 ^ a * 9)
    (hS : ∀ S : Sylow 3 (MulAut N), Nat.card S ≤ B)
    (hR : ∀ U : Subgroup (MulAut N), Nat.card U = 9 → Nat.card (normalizerSylowTwo U) ≤ D)
    (hfixed : 2 ^ n ≤ 16 * C) :
    gWith (fun E => ¬ HasNormalPrime 3 E ∧
      (¬ ∃ L : Subgroup E, L.Normal ∧ Nat.card L = 9) ∧
      Nonempty (GroupExtension N E (H ⋊[φ] T))) (2 ^ a * 9) ≤
      B ^ 2 * D ^ Nat.card I * C ^ (u + 1).choose 2 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
    DFunLike.coe_injective
  let R : Sylow 3 (MulAut N) := default
  let A (a : (H →* MulAut N) × (I → MulAut N)) : Prop :=
    a.1.range ≤ R ∧ Function.Injective a.1 ∧
      ∀ i, a.2 i ∈ normalizerSylowTwo a.1.range
  have hsurj := FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hz
  let word (t : T) := if t = 1 then 1 else Function.surjInv hsurj t
  have h1 : word 1 = 1 := by simp [word]
  have hw (t : T) : FreeGroup.lift z (word t) = t := by
    by_cases h : t = 1 <;> simp [word, h, Function.surjInv_eq]
  let Good (E : FiniteGrp.{0}) := Nat.card E = 2 ^ a * 9 ∧ ¬ HasNormalPrime 3 E ∧ (¬ ∃ L : Subgroup E, L.Normal ∧ Nat.card L = 9)
  have hcover (E : FiniteGrp.{0}) (S : GroupExtension N E (H ⋊[φ] T)) (h : Good E) :
      ∃ (S' : GroupExtension N E (H ⋊[φ] T)) (α : H →* E) (l : I → E),
        (∀ h, S'.rightHom (α h) = inl h) ∧
        (∀ i, S'.rightHom (l i) = inr (z i)) ∧
        (∀ i h, l i * α h = α (φ (z i) h) * l i) ∧
        A (S'.conjAct.comp α, fun i => S'.conjAct (l i)) := by
    obtain ⟨hE, hthree, hnine⟩ := h
    obtain ⟨D, K, hK, hLift⟩ :=
      S.exists_semidirectSection_with_complementLift_in_two_subgroup_of_nine_or_fifteen
        (k := 9) (Or.inl rfl) hN hH hT
    let α := D.normalLift
    let l (i : I) := D.complementLift (z i)
    let L := K ⊓ Subgroup.normalizer (α.range : Set E)
    have hL : IsPGroup 2 L := hK.to_le inf_le_left
    have hl (i : I) : l i ∈ L := ⟨hLift (z i), complementLift_mem_normalizer D (z i)⟩
    let f := S.conjAct.comp α
    have hHp := IsPGroup.of_card (p := 3) (n := 2) hH
    obtain ⟨U, hU⟩ := (hHp.of_surjective f.rangeRestrict f.rangeRestrict_surjective).exists_le_sylow
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq (MulAut N) U R
    let S₁ := changeKernel a⁻¹ S
    have hAct : (S₁.conjAct.comp α).range ≤ R := by
      have he : S₁.conjAct.comp α = (MulAut.conj a).toMonoidHom.comp f := by
        apply MonoidHom.ext
        intro h
        change (changeKernel a⁻¹ S).conjAct (α h) = _
        rw [conjAct_changeKernel_eq, inv_inv]
        rfl
      rw [he, MonoidHom.range_comp, ← congrArg Sylow.toSubgroup ha]
      exact Subgroup.map_mono hU
    obtain ⟨e, hImage, hActions⟩ :=
      exists_changeKernel_normalizerSylowTwo S₁ α L l hL inf_le_right hl
    let S₂ := changeKernel e S₁
    let D₂ := S₂.semidirectSectionOfGeneratorLifts α D.normalLift_rightHom z word hw h1 l
      (fun i => D.complementLift_rightHom (z i)) (fun i => D.commute (z i))
    have hfaithful := hall_nine_action_injective hE hH hthree hnine S₂ D₂
    refine ⟨S₂, α, l, D.normalLift_rightHom, (fun i => D.complementLift_rightHom (z i)),
      (fun i => D.commute (z i)), ?_⟩
    change (S₂.conjAct.comp α).range ≤ R ∧ Function.Injective (S₂.conjAct.comp α) ∧
      ∀ i, S₂.conjAct (l i) ∈ normalizerSylowTwo (S₂.conjAct.comp α).range
    rw [hImage]
    exact ⟨hAct, hfaithful, hActions⟩
  have hfix (a) (ha : A a) : Nat.card {x : N // ∀ h : H, a.1 h x = x} ≤ C := by
    have h := sixteen_mul_card_common_fixed_le (IsPGroup.of_card hN) hH a.1 ha.2.1
    exact Nat.le_of_mul_le_mul_left ((h.trans_eq hN).trans hfixed) (by decide)
  have hcount := gWith_semidirect_le_of_fixed_relator_cover φ z hz hTcard Good A hfix
    (card_faithful_action_pairs hH R (hS R) hR) hcover
  rw [hsize] at hcount
  exact (Higman.gWith_le_of_order_cover (Q := fun E => Good E ∧ Nonempty (GroupExtension N E (H ⋊[φ] T)))
    (fun E hE h => ⟨⟨hE, h.1, h.2.1⟩, h.2.2⟩)).trans hcount

end Erdos1160

/-- info: 'Erdos1160.hall_nine_semidirect_core_le_fixed_relators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.hall_nine_semidirect_core_le_fixed_relators
