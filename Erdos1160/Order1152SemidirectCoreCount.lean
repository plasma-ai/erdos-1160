module

public import Erdos1160.Order1152FaithfulHallAction
public import Erdos1160.NormalizerSylowTwo

import Erdos1160.OrderNineBinaryCommonFixed
import Erdos1160.OrderOneHundredFortySeven
import Erdos1160.SemidirectFixedTransitions
import Erdos1160.SemidirectGeneratorLifts
import Erdos1160.SplitActionCount
import all Erdos1160.SemidirectOddActionCover
import all Erdos1160.GeneratorExtensionCount

/-!
# Counting core extensions with a faithful Hall action

The normalization puts the Hall action and the complementary conjugations
in Sylow subgroups of the relevant automorphism groups. Each transition is
fixed by the Hall action, giving a smaller code for the extension.
-/

@[expose] public section

namespace Erdos1160

open SemidirectProduct Finset

private theorem card_faithful_action_pairs {N H I : Type}
    [Group N] [Finite N] [Group H] [Finite H] [Finite I] [Fact (Nat.Prime 3)]
    (hH : Nat.card H = 9) (S : Sylow 3 (MulAut N)) {B D : ℕ} (hS : Nat.card S ≤ B)
    (hR : ∀ U : Subgroup (MulAut N), Nat.card U = 9 → Nat.card (normalizerSylowTwo U) ≤ D) :
    Nat.card {a : (H →* MulAut N) × (I → MulAut N) //
      a.1.range ≤ S ∧ Function.Injective a.1 ∧
        ∀ i, a.2 i ∈ normalizerSylowTwo a.1.range} ≤ B ^ 2 * D ^ Nat.card I := by
  classical
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
    DFunLike.coe_injective
  let : Finite (H →* MulAut N) := Finite.of_injective (fun f : H →* MulAut N =>
    (f : H → MulAut N)) DFunLike.coe_injective
  let : Finite (H →* S) := Finite.of_injective (fun f : H →* S => (f : H → S))
    DFunLike.coe_injective
  let A := {f : H →* MulAut N // f.range ≤ S ∧ Function.Injective f}
  let X := {a : (H →* MulAut N) × (I → MulAut N) //
    a.1.range ≤ S ∧ Function.Injective a.1 ∧ ∀ i, a.2 i ∈ normalizerSylowTwo a.1.range}
  let Y := Σ f : A, I → normalizerSylowTwo f.val.range
  let e (a : X) : Y := ⟨⟨a.val.1, a.property.1, a.property.2.1⟩,
    fun i => ⟨a.val.2 i, a.property.2.2 i⟩⟩
  let forget (a : Y) : (H →* MulAut N) × (I → MulAut N) :=
    (a.1.val, fun i => (a.2 i : MulAut N))
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg forget h)
  let j (a : A) : H →* S := a.val.codRestrict S fun h => a.property.1 ⟨h, rfl⟩
  have hj : Function.Injective j := by
    intro a b h
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    exact congrArg (fun f : H →* S => (f x : MulAut N)) h
  have hA : Nat.card A ≤ B ^ 2 := by
    calc
      _ ≤ Nat.card (H →* S) := Nat.card_le_card_of_injective j hj
      _ ≤ Nat.card S ^ Group.rank H := card_monoidHom_le_card_pow_rank
      _ ≤ B ^ Group.rank H := Nat.pow_le_pow_left hS _
      _ ≤ B ^ 2 := Nat.pow_le_pow_right (Nat.card_pos.trans_le hS)
        (rank_le_two_of_card_prime_sq Nat.prime_three hH)
  let : Fintype A := Fintype.ofFinite _
  calc
    _ ≤ Nat.card Y := Nat.card_le_card_of_injective e he
    _ = ∑ f : A, Nat.card (I → normalizerSylowTwo f.val.range) := Nat.card_sigma
    _ ≤ ∑ _ : A, D ^ Nat.card I := sum_le_sum fun f _ => by
      have hf : Nat.card f.val.range = 9 :=
        (Nat.card_congr (MonoidHom.ofInjective f.property.2).toEquiv).symm.trans hH
      rw [Nat.card_fun]
      exact Nat.pow_le_pow_left (hR f.val.range hf) _
    _ = Nat.card A * D ^ Nat.card I := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ hA

/-- The core extension count uses normalizer bounds for the faithful Hall images of order nine. -/
theorem hall_nine_semidirect_core_le_without_identity_row
    (N H T I : Type) [Group N] [Finite N] [Group H] [Finite H] [Group T] [Finite T] [Finite I]
    [Fact (Nat.Prime 3)] (φ : T →* MulAut H) (z : I → T) (hz : Subgroup.closure (Set.range z) = ⊤)
    {a n B D C : ℕ} (hN : Nat.card N = 2 ^ n) (hH : Nat.card H = 9) (hT : IsPGroup 2 T)
    (hsize : Nat.card N * Nat.card (H ⋊[φ] T) = 2 ^ a * 9)
    (hS : ∀ S : Sylow 3 (MulAut N), Nat.card S ≤ B)
    (hR : ∀ U : Subgroup (MulAut N), Nat.card U = 9 → Nat.card (normalizerSylowTwo U) ≤ D)
    (hfixed : 2 ^ n ≤ 16 * C) :
    gWith (fun E => ¬ HasNormalPrime 3 E ∧
      (¬ ∃ L : Subgroup E, L.Normal ∧ Nat.card L = 9) ∧
      Nonempty (GroupExtension N E (H ⋊[φ] T))) (2 ^ a * 9) ≤
      B ^ 2 * D ^ Nat.card I * C ^ ((Nat.card T - 1) * Nat.card I) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
    DFunLike.coe_injective
  let R : Sylow 3 (MulAut N) := default
  let A (a : (H →* MulAut N) × (I → MulAut N)) : Prop :=
    a.1.range ≤ R ∧ Function.Injective a.1 ∧
      ∀ i, a.2 i ∈ normalizerSylowTwo a.1.range
  have hsurj := FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hz
  let word (t : T) := if t = 1 then 1 else if h : ∃ i, z i = t then FreeGroup.of h.choose else Function.surjInv hsurj t
  have h1 : word 1 = 1 := by simp [word]
  have hw (t : T) : FreeGroup.lift z (word t) = t := by
    by_cases h : t = 1
    · simp [word, h]
    by_cases he : ∃ i, z i = t
    · simp [word, h, he, he.choose_spec]
    · simp [word, h, he, Function.surjInv_eq]
  let rows : Set T := {t | t ≠ 1}
  have hcover : classesWith (fun E => ¬ HasNormalPrime 3 E ∧
      (¬ ∃ L : Subgroup E, L.Normal ∧ Nat.card L = 9) ∧
      Nonempty (GroupExtension N E (H ⋊[φ] T))) (2 ^ a * 9) ⊆
      classesWith (fun E => ∃ S : GroupExtension N E (H ⋊[φ] T),
        ∃ D : S.SemidirectSection, ∃ l : I → E,
          (∀ i, S.rightHom (l i) = inr (z i)) ∧
          (∀ t, D.complementLift t = FreeGroup.lift l (word t)) ∧
          (∀ i h, l i * D.normalLift h = D.normalLift (φ (z i) h) * l i) ∧
          A (S.conjAct.comp D.normalLift, fun i => S.conjAct (l i)) ∧
          ∀ t ∉ rows, ∀ i, D.toSection.kernelCoordinate (D.complementLift t * l i) = 1)
      (Nat.card N * Nat.card (H ⋊[φ] T)) := by
    rintro _ ⟨E, ⟨hE, hthree, hnine, ⟨S⟩⟩, rfl⟩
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
    have hlgen (i : I) : D₂.complementLift (z i) = l i := by
      change FreeGroup.lift l (word (z i)) = D.complementLift (z i)
      by_cases hi : z i = 1
      · rw [hi, h1, map_one, D.complementLift_one]
      have he : ∃ j, z j = z i := ⟨i, rfl⟩
      simp only [word, ite_eq_right hi, dite_eq_left he, FreeGroup.lift_apply_of]
      exact congrArg D.complementLift he.choose_spec
    have hrow (t : T) (ht : t ∉ rows) (i : I) :
        D₂.toSection.kernelCoordinate (D₂.complementLift t * l i) = 1 := by
      have ht1 : t = 1 := Classical.not_not.mp ht
      rw [ht1, D₂.complementLift_one, one_mul, ← hlgen i, ← D₂.section_inr,
        GroupExtension.kernelCoordinate_section]
    have hfaithful := hall_nine_action_injective hE hH hthree hnine S₂ D₂
    refine ⟨E, ⟨hE.trans hsize.symm, S₂, D₂, l, (fun i => D.complementLift_rightHom (z i)),
      (fun _ => rfl), (fun i => D.commute (z i)), ?_, hrow⟩, rfl⟩
    change (S₂.conjAct.comp α).range ≤ R ∧ Function.Injective (S₂.conjAct.comp α) ∧
      ∀ i, S₂.conjAct (l i) ∈ normalizerSylowTwo (S₂.conjAct.comp α).range
    rw [hImage]
    exact ⟨hAct, hfaithful, hActions⟩
  have hfix (a) (ha : A a) : Nat.card {x : N // ∀ h : H, a.1 h x = x} ≤ C := by
    have h := sixteen_mul_card_common_fixed_le (IsPGroup.of_card hN) hH a.1 ha.2.1
    exact Nat.le_of_mul_le_mul_left ((h.trans_eq hN).trans hfixed) (by decide)
  have hcount := gWith_semidirect_extension_fixed_rows_le N H T I φ z word hw rows A C hfix
  have hU : Nat.card rows = Nat.card T - 1 := by
    let : Fintype T := Fintype.ofFinite _
    change Nat.card {t : T // ¬ t = 1} = _
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  rw [hU] at hcount
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans <|
    hcount.trans (Nat.mul_le_mul_right _ (card_faithful_action_pairs hH R (hS R) hR))

/-- The core extension count uses normalizer bounds for the faithful Hall images of order nine. -/
theorem hall_nine_semidirect_core_le_of_order_nine_normalizers
    (N H T I : Type) [Group N] [Finite N] [Group H] [Finite H] [Group T] [Finite T] [Finite I]
    [Fact (Nat.Prime 3)] (φ : T →* MulAut H) (z : I → T) (hz : Subgroup.closure (Set.range z) = ⊤)
    {a n B D C : ℕ} (hN : Nat.card N = 2 ^ n) (hH : Nat.card H = 9) (hT : IsPGroup 2 T)
    (hsize : Nat.card N * Nat.card (H ⋊[φ] T) = 2 ^ a * 9)
    (hS : ∀ S : Sylow 3 (MulAut N), Nat.card S ≤ B)
    (hR : ∀ U : Subgroup (MulAut N), Nat.card U = 9 → Nat.card (normalizerSylowTwo U) ≤ D)
    (hfixed : 2 ^ n ≤ 16 * C) :
    gWith (fun E => ¬ HasNormalPrime 3 E ∧
      (¬ ∃ L : Subgroup E, L.Normal ∧ Nat.card L = 9) ∧
      Nonempty (GroupExtension N E (H ⋊[φ] T))) (2 ^ a * 9) ≤
      B ^ 2 * D ^ Nat.card I * C ^ (Nat.card T * Nat.card I) := by
  have h := hall_nine_semidirect_core_le_without_identity_row N H T I φ z hz hN hH hT hsize hS hR hfixed
  have hC : 0 < C := by
    by_contra! hc
    rw [Nat.eq_zero_of_le_zero hc, mul_zero] at hfixed
    exact (Nat.two_pow_pos n).not_ge hfixed
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hC
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _))))

/-- The core extension count with bounded Sylow automorphisms and Hall-fixed transitions. -/
theorem hall_nine_semidirect_core_le
    (N H T I : Type) [Group N] [Finite N] [Group H] [Finite H] [Group T] [Finite T] [Finite I]
    [Fact (Nat.Prime 3)] (φ : T →* MulAut H) (z : I → T) (hz : Subgroup.closure (Set.range z) = ⊤)
    {a n B D C : ℕ} (hN : Nat.card N = 2 ^ n) (hH : Nat.card H = 9) (hT : IsPGroup 2 T)
    (hsize : Nat.card N * Nat.card (H ⋊[φ] T) = 2 ^ a * 9)
    (hS : ∀ S : Sylow 3 (MulAut N), Nat.card S ≤ B)
    (hR : ∀ U : Subgroup (MulAut N), Nat.card (normalizerSylowTwo U) ≤ D)
    (hfixed : 2 ^ n ≤ 16 * C) :
    gWith (fun E => ¬ HasNormalPrime 3 E ∧
      (¬ ∃ L : Subgroup E, L.Normal ∧ Nat.card L = 9) ∧
      Nonempty (GroupExtension N E (H ⋊[φ] T))) (2 ^ a * 9) ≤
      B ^ 2 * D ^ Nat.card I * C ^ (Nat.card T * Nat.card I) :=
  hall_nine_semidirect_core_le_of_order_nine_normalizers N H T I φ z hz hN hH hT hsize hS
    (fun U _ => hR U) hfixed

/-- The core extension count with bounded Sylow automorphisms and Hall-fixed transitions. -/
theorem order1152_semidirect_core_le
    (N H T I : Type) [Group N] [Finite N] [Group H] [Finite H] [Group T] [Finite T] [Finite I]
    [Fact (Nat.Prime 3)] (φ : T →* MulAut H) (z : I → T) (hz : Subgroup.closure (Set.range z) = ⊤)
    {n B D C : ℕ} (hN : Nat.card N = 2 ^ n) (hH : Nat.card H = 9) (hT : IsPGroup 2 T)
    (hsize : Nat.card N * Nat.card (H ⋊[φ] T) = 1152)
    (hS : ∀ S : Sylow 3 (MulAut N), Nat.card S ≤ B)
    (hR : ∀ U : Subgroup (MulAut N), Nat.card (normalizerSylowTwo U) ≤ D)
    (hfixed : 2 ^ n ≤ 16 * C) :
    gWith (fun E => ¬ HasNormalPrime 3 E ∧
      (¬ ∃ L : Subgroup E, L.Normal ∧ Nat.card L = 9) ∧
      Nonempty (GroupExtension N E (H ⋊[φ] T))) 1152 ≤
      B ^ 2 * D ^ Nat.card I * C ^ (Nat.card T * Nat.card I) :=
  hall_nine_semidirect_core_le N H T I φ z hz (a := 7) hN hH hT hsize hS hR hfixed

end Erdos1160

/--
info: 'Erdos1160.hall_nine_semidirect_core_le_of_order_nine_normalizers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.hall_nine_semidirect_core_le_of_order_nine_normalizers
