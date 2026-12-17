module

public import Erdos1160.TernaryDisplacementQuadraticCover
import Erdos1160.PrimeLiftIntertwiner
import Erdos1160.HigmanClassTwo
import all Erdos1160.FrattiniSquareParent
import all Erdos1160.BinaryFrattiniFixedTernaryAction

/-! # A finite catalogue of intrinsic displacement groups with marked rotation -/

@[expose] public section

namespace Erdos1160.Higman

open Subgroup

private theorem exists_cyclicHom_of_order_three {E : Type*} [Group E]
    (a : E) (ha : orderOf a = 3) :
    ∃ f : Multiplicative (ZMod 3) →* E, f (Multiplicative.ofAdd 1) = a := by
  let C := zpowers a
  let g : C := ⟨a, mem_zpowers a⟩
  have hgen (x : C) : x ∈ zpowers g := by
    obtain ⟨i, hi⟩ := x.property
    exact ⟨i, Subtype.ext hi⟩
  have hc : Nat.card C = 3 := (Nat.card_zpowers a).trans ha
  let e : Multiplicative (ZMod 3) ≃* C := zmodMulEquivOfGenerator hgen hc
  refine ⟨C.subtype.comp e.toMonoidHom, ?_⟩
  exact congrArg Subtype.val (zmodMulEquivOfGenerator_apply_ofAdd_one hgen hc)

private theorem exists_intertwiner_of_cube_one_frattini_eq {M : Type*} [Group M] [Finite M]
    (hM : IsPGroup 2 M) (r s : MulAut M) (hr : r ^ 3 = 1) (hs : s ^ 3 = 1)
    (he : frattiniQuotientMulAut M r = frattiniQuotientMulAut M s) :
    ∃ e : MulAut M, e * r = s * e := by
  let f := frattiniQuotientMulAut M
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut M) :=
    Finite.of_injective (fun a : MulAut M => (a : M → M)) DFunLike.coe_injective
  have hK := isPGroup_ker_frattiniQuotientMulAut M hM
  by_cases h : f r = 1
  · have h1 (a : MulAut M) (ha : a ^ 3 = 1) (hfa : f a = 1) : a = 1 := by
      let u : f.ker := ⟨a, hfa⟩
      exact congrArg Subtype.val (eq_one_of_binary_cube_eq_one hK u (Subtype.ext ha))
    rw [h1 r hr h, h1 s hs (he ▸ h)]
    exact ⟨1, rfl⟩
  have hne (a : MulAut M) (hfa : f a = f r) : a ≠ 1 := by
    intro ha
    exact h (hfa.symm.trans (ha ▸ map_one f))
  have hord (a : MulAut M) (hfa : f a = f r) (ha : a ^ 3 = 1) : orderOf a = 3 :=
    ((Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one ha)).resolve_left
      (fun h₁ => hne a hfa (orderOf_eq_one_iff.mp h₁))
  obtain ⟨ρ, hρ⟩ := exists_cyclicHom_of_order_three r (hord r rfl hr)
  obtain ⟨σ, hσ⟩ := exists_cyclicHom_of_order_three s (hord s he.symm hs)
  let C := Multiplicative (ZMod 3)
  let z : C := Multiplicative.ofAdd 1
  have hgen (x : C) : x ∈ zpowers z := by
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
    refine ⟨k, Multiplicative.toAdd.injective ?_⟩
    change k • (1 : ZMod 3) = x.toAdd
    simpa only [zsmul_eq_mul, mul_one] using hk
  have hproj : f.comp ρ = f.comp σ := (MonoidHom.eq_iff_eq_on_generator hgen _ _).mpr (by
    change f (ρ z) = f (σ z)
    rw [show ρ z = r from hρ, show σ z = s from hσ, he])
  have hC : Nat.card C = 3 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hi : Function.Injective (f.comp ρ) := by
    let : Fact (Nat.card C).Prime := ⟨hC ▸ Nat.prime_three⟩
    apply (MonoidHom.ker_eq_bot_iff _).mp
    refine ((f.comp ρ).ker.eq_bot_or_eq_top_of_prime_card).resolve_right ?_
    intro htop
    apply h
    have hx := DFunLike.congr_fun (MonoidHom.ker_eq_top_iff.mp htop) z
    change f (ρ z) = 1 at hx
    rwa [show ρ z = r from hρ] at hx
  obtain ⟨j, hj⟩ := hK.exists_card_eq
  have hker : ¬ 3 ∣ Nat.card f.ker := by
    rw [show Nat.card f.ker = 2 ^ j from hj]
    exact fun hd => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
  obtain ⟨e, _, hconj⟩ := exists_intertwiner_mem_ker_of_prime_card f ρ σ hC hker hproj hi
  exact ⟨e, by simpa only [hρ, hσ] using hconj (Multiplicative.ofAdd 1)⟩

/-- Only families admitting a lifting rotation are needed in the marked catalogue. -/
abbrev FixedTargetRotationModels {d : ℕ}
    (a : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2)) (w : ℕ) : Type :=
  {c : FixedTargetQuadraticFamilies a w // ∃ r : MulAut (HG c.val), r ^ 3 = 1 ∧
    ∀ y : HG c.val, (r y).v = a y.v}

/-- Choose one rotation above the normalized quotient action for each model. -/
noncomputable def fixedTargetRotationModelAction {d w : ℕ}
    {a : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2)}
    (c : FixedTargetRotationModels a w) : MulAut (HG c.val.val) := c.property.choose

/-- The marked catalogue has at most the same number of entries as the quadratic family. -/
theorem card_fixedTargetRotationModels_le {x w : ℕ}
    (a : (Fin (2 * x) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * x) → ZMod 2))
    (ha : a ^ 3 = 1) (hfree : ∀ v, a v = v → v = 0) :
    Nat.card (FixedTargetRotationModels a w) ≤ 2 ^ (w * x * x) :=
  (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
    (card_fixedTargetQuadraticFamilies_le a ha hfree)

private theorem frattini_eq_of_same_model_first_action {d w : ℕ} {c : Idx d → Fin w → ZMod 2}
    (hc : Spans c) (r s : MulAut (HG c)) (h : ∀ y : HG c, (r y).v = (s y).v) :
    frattiniQuotientMulAut (HG c) r = frattiniQuotientMulAut (HG c) s := by
  let : Finite (HG c) := Finite.of_equiv _ (equivProd c).symm
  have hM : IsPGroup 2 (HG c) := IsPGroup.of_card (card_HG c)
  apply MulEquiv.ext
  intro q
  obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective (frattini (HG c)) q
  change (↑(r y) : HG c ⧸ frattini (HG c)) = ↑(s y)
  apply QuotientGroup.eq_iff_div_mem.mpr
  have hz : ((r y / s y : HG c)).v = 0 := by
    rw [div_eq_mul_inv, mul_v]
    change (r y).v + -(s y).v = 0
    rw [h, add_neg_cancel]
  exact (frattini_eq_square_closure hM).symm ▸
    ((mem_square_closure_HG_iff hc _).mpr hz)

private theorem exists_intertwiner_of_same_model_action {d w : ℕ}
    {a : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2)} (c : FixedTargetRotationModels a w)
    (r : MulAut (HG c.val.val)) (hr : r ^ 3 = 1)
    (hr' : ∀ y : HG c.val.val, (r y).v = a y.v) :
    ∃ e : MulAut (HG c.val.val), e * fixedTargetRotationModelAction c = r * e := by
  let b := c.val.val
  let s := fixedTargetRotationModelAction c
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (HG b) := Finite.of_equiv _ (equivProd b).symm
  have hM : IsPGroup 2 (HG b) := IsPGroup.of_card (card_HG b)
  have hs : s ^ 3 = 1 := c.property.choose_spec.1
  have hs' : ∀ y : HG b, (s y).v = a y.v := c.property.choose_spec.2
  exact exists_intertwiner_of_cube_one_frattini_eq hM s r hs hr
    (frattini_eq_of_same_model_first_action c.val.property.1 s r (fun y => (hs' y).trans (hr' y).symm))

/-- Every displacement group in the profile is equivariantly isomorphic to a
catalogue entry with its chosen rotation. -/
theorem exists_displacementSubgroup_fixedTargetRotationModel {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (a : MulAut G) (ha3 : a ^ 3 = 1)
    (ha : ∀ y ∈ frattini G, a y = y)
    {x w : ℕ} (hx : Group.rank (displacementSubgroup a) = 2 * x)
    (hw : Nat.card (frattini (displacementSubgroup a)) = 2 ^ w)
    (A : (Fin (2 * x) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * x) → ZMod 2))
    (hA : A ^ 3 = 1) (hfree : ∀ v, A v = v → v = 0) :
    ∃ c : FixedTargetRotationModels A w, ∃ u : HG c.val.val ≃* displacementSubgroup a,
      ∀ y : HG c.val.val, u (fixedTargetRotationModelAction c y) =
        displacementSubgroupAction a (u y) := by
  obtain ⟨d, u, hu⟩ := exists_displacementSubgroup_fixedTargetQuadraticModel hG a ha3 ha hx hw A hA hfree
  let b := displacementSubgroupAction a
  let r := MulAut.congr u.symm b
  have hr : r ^ 3 = 1 := by
    change (MulAut.congr u.symm b) ^ 3 = 1
    rw [← map_pow, displacementSubgroupAction_cube a ha3, map_one]
  let c : FixedTargetRotationModels A w := ⟨d, r, hr, hu⟩
  obtain ⟨e, he⟩ := exists_intertwiner_of_same_model_action c r hr hu
  refine ⟨c, e.trans u, fun y => ?_⟩
  have hy := DFunLike.congr_fun he y
  change e (fixedTargetRotationModelAction c y) = u.symm (b (u (e y))) at hy
  change u (e (fixedTargetRotationModelAction c y)) = b (u (e y))
  rw [hy, u.apply_symm_apply]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_fixedTargetRotationModels_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_fixedTargetRotationModels_le

/-- info: 'Erdos1160.Higman.exists_displacementSubgroup_fixedTargetRotationModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_displacementSubgroup_fixedTargetRotationModel
