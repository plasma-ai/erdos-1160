module

public import Erdos1160.FaithfulFifteenHallAction
public import Erdos1160.FifteenSmallActionCover
public import Erdos1160.NormalizerSylowTwo

import Erdos1160.SemidirectFixedTransitions
import Erdos1160.SemidirectGeneratorLifts
import Erdos1160.SplitActionCount
import all Erdos1160.SemidirectOddActionCover

/-!
# Core extensions at order 3840 with a faithful action of order fifteen
-/

@[expose] public section

open SemidirectProduct Finset

namespace Erdos1160

private theorem card_action_pairs_le_of_range_cover {N H I : Type}
    [Group N] [Finite N] [Group H] [Finite H] [Finite I]
    (A : Subgroup (MulAut N) → Prop) {B D : ℕ}
    (hA : Nat.card {f : H →* MulAut N // A f.range} ≤ B)
    (hR : ∀ f : H →* MulAut N, Function.Injective f →
      Nat.card (normalizerSylowTwo f.range) ≤ D) :
    Nat.card {a : (H →* MulAut N) × (I → MulAut N) // A a.1.range ∧
      Function.Injective a.1 ∧ ∀ i, a.2 i ∈ normalizerSylowTwo a.1.range} ≤
      B * D ^ Nat.card I := by
  classical
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
    DFunLike.coe_injective
  let : Finite (H →* MulAut N) := Finite.of_injective (fun f : H →* MulAut N =>
    (f : H → MulAut N)) DFunLike.coe_injective
  let F := {f : H →* MulAut N // A f.range ∧ Function.Injective f}
  let X := {a : (H →* MulAut N) × (I → MulAut N) // A a.1.range ∧
    Function.Injective a.1 ∧ ∀ i, a.2 i ∈ normalizerSylowTwo a.1.range}
  let Y := Σ f : F, I → normalizerSylowTwo f.val.range
  let e (a : X) : Y := ⟨⟨a.val.1, a.property.1, a.property.2.1⟩,
    fun i => ⟨a.val.2 i, a.property.2.2 i⟩⟩
  let forget (a : Y) : (H →* MulAut N) × (I → MulAut N) :=
    (a.1.val, fun i => (a.2 i : MulAut N))
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg forget h)
  let : Fintype F := Fintype.ofFinite _
  calc
    Nat.card X ≤ Nat.card Y := Nat.card_le_card_of_injective e he
    _ = ∑ f : F, Nat.card (I → normalizerSylowTwo f.val.range) := Nat.card_sigma
    _ ≤ ∑ _ : F, D ^ Nat.card I := sum_le_sum fun f _ => by
      rw [Nat.card_fun]
      exact Nat.pow_le_pow_left (hR f.val f.property.2) _
    _ = Nat.card F * D ^ Nat.card I := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ <| (Nat.card_le_card_of_injective
      (fun f : F => (⟨f.val, f.property.1⟩ : {f : H →* MulAut N // A f.range}))
      (fun _ _ h => Subtype.ext
        (congrArg (fun f : {f : H →* MulAut N // A f.range} => f.val) h))).trans hA

/-- The order-3840 core extension count records at most one normalized
action for each pair of odd generator images, one automorphism for each
complement generator, and a fixed-subgroup value for each transition. -/
theorem order3840_semidirect_core_le
    (N H T I : Type) [Group N] [Finite N] [Group H] [Finite H] [Group T] [Finite T] [Finite I]
    (φ : T →* MulAut H) (z : I → T) (hz : Subgroup.closure (Set.range z) = ⊤)
    {n D C : ℕ} (hN : Nat.card N = 2 ^ n) (hn₁ : 4 ≤ n) (hn₂ : n ≤ 7)
    (hH : Nat.card H = 15) (hT : IsPGroup 2 T)
    (hsize : Nat.card N * Nat.card (H ⋊[φ] T) = 3840)
    (hR : ∀ U : Subgroup (MulAut N), Nat.card U = 15 → Nat.card (normalizerSylowTwo U) ≤ D)
    (hfixed : 2 ^ n ≤ 16 * C) :
    gWith (fun E => ¬ HasNormalPrime 3 E ∧ ¬ HasNormalPrime 5 E ∧
      Nonempty (GroupExtension N E (H ⋊[φ] T))) 3840 ≤
      (if n ≤ 5 then 45 else 405) * D ^ Nat.card I * C ^ (Nat.card T * Nat.card I) := by
  classical
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
    DFunLike.coe_injective
  obtain ⟨A₀, hA, hrep⟩ := exists_small_odd_fifteen_action_range_predicate hN (by omega) hH
  let A (a : (H →* MulAut N) × (I → MulAut N)) : Prop := A₀ a.1.range ∧
    Function.Injective a.1 ∧ ∀ i, a.2 i ∈ normalizerSylowTwo a.1.range
  have hsurj := FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hz
  let word (t : T) := if t = 1 then 1 else Function.surjInv hsurj t
  have h1 : word 1 = 1 := by simp [word]
  have hw (t : T) : FreeGroup.lift z (word t) = t := by
    by_cases h : t = 1 <;> simp [word, h, Function.surjInv_eq]
  have hcover : classesWith (fun E => ¬ HasNormalPrime 3 E ∧ ¬ HasNormalPrime 5 E ∧
      Nonempty (GroupExtension N E (H ⋊[φ] T))) 3840 ⊆
      classesWith (fun E => ∃ S : GroupExtension N E (H ⋊[φ] T),
        ∃ D : S.SemidirectSection, ∃ l : I → E,
          (∀ i, S.rightHom (l i) = inr (z i)) ∧
          (∀ t, D.complementLift t = FreeGroup.lift l (word t)) ∧
          (∀ i h, l i * D.normalLift h = D.normalLift (φ (z i) h) * l i) ∧
          A (S.conjAct.comp D.normalLift, fun i => S.conjAct (l i)))
      (Nat.card N * Nat.card (H ⋊[φ] T)) := by
    rintro _ ⟨E, ⟨hE, hthree, hfive, ⟨S⟩⟩, rfl⟩
    obtain ⟨D, K, hK, hLift⟩ :=
      S.exists_semidirectSection_with_complementLift_in_two_subgroup_of_nine_or_fifteen
        (k := 15) (Or.inr rfl) hN hH hT
    let α := D.normalLift
    let l (i : I) := D.complementLift (z i)
    let L := K ⊓ Subgroup.normalizer (α.range : Set E)
    have hL : IsPGroup 2 L := hK.to_le inf_le_left
    have hl (i : I) : l i ∈ L := ⟨hLift (z i), complementLift_mem_normalizer D (z i)⟩
    let f := S.conjAct.comp α
    obtain ⟨a, ha⟩ := hrep f
    let S₁ := changeKernel a⁻¹ S
    have hAct : A₀ (S₁.conjAct.comp α).range := by
      have he : S₁.conjAct.comp α = (MulAut.conj a).toMonoidHom.comp f := by
        apply MonoidHom.ext
        intro h
        change (changeKernel a⁻¹ S).conjAct (α h) = _
        rw [conjAct_changeKernel_eq, inv_inv]
        rfl
      rw [he]
      exact ha
    obtain ⟨e, hImage, hActions⟩ :=
      exists_changeKernel_normalizerSylowTwo S₁ α L l hL inf_le_right hl
    let S₂ := changeKernel e S₁
    let D₂ := S₂.semidirectSectionOfGeneratorLifts α D.normalLift_rightHom z word hw h1 l
      (fun i => D.complementLift_rightHom (z i)) (fun i => D.commute (z i))
    have h₃ : (Nat.card E).factorization 3 = 1 := by rw [hE]; decide +kernel
    have h₅ : (Nat.card E).factorization 5 = 1 := by rw [hE]; decide +kernel
    have hfaithful := hall_fifteen_action_injective_of_factorization_one hH h₃ h₅ hthree hfive S₂ D₂
    refine ⟨E, ⟨hE.trans hsize.symm, S₂, D₂, l, (fun i => D.complementLift_rightHom (z i)),
      (fun _ => rfl), (fun i => D.commute (z i)), ?_⟩, rfl⟩
    change A₀ (S₂.conjAct.comp α).range ∧ Function.Injective (S₂.conjAct.comp α) ∧
      ∀ i, S₂.conjAct (l i) ∈ normalizerSylowTwo (S₂.conjAct.comp α).range
    rw [hImage]
    exact ⟨hAct, hfaithful, hActions⟩
  have hfix (a) (ha : A a) : Nat.card {x : N // ∀ h : H, a.1 h x = x} ≤ C := by
    have h := hall_fifteen_fixed_card_bound hN hn₁ hn₂ hH a.1 ha.2.1
    exact Nat.le_of_mul_le_mul_left (h.trans hfixed) (by decide)
  have hcount := gWith_semidirect_extension_fixed_transitions_le N H T I φ z word hw A C hfix
  have hnormalizer (f : H →* MulAut N) (hf : Function.Injective f) :
      Nat.card (normalizerSylowTwo f.range) ≤ D :=
    hR f.range ((Nat.card_congr (MonoidHom.ofInjective hf).symm.toEquiv).trans hH)
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans <|
    hcount.trans (Nat.mul_le_mul_right _ (card_action_pairs_le_of_range_cover A₀ hA hnormalizer))

end Erdos1160

/-- info: 'Erdos1160.order3840_semidirect_core_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order3840_semidirect_core_le
