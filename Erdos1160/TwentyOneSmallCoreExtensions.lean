module

public import Erdos1160.SemidirectTwentyOneNormalizer
public import Erdos1160.TwentyOneSmallActionCover
public import Erdos1160.SemidirectFixedRelatorCount
import all Erdos1160.Order1920CoreQuotientCount
import all Erdos1160.SemidirectOddActionCover
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # Counting extensions with a binary kernel and Hall factor of order twenty-one -/

@[expose] public section

open Finset SemidirectProduct

namespace Erdos1160

private theorem card_action_pairs_le {N H I : Type}
    [Group N] [Finite N] [Group H] [Finite H] [Finite I]
    (A : Subgroup (MulAut N) → Prop) {B D : ℕ}
    (hA : Nat.card {f : H →* MulAut N // A f.range} ≤ B)
    (hR : ∀ U : Subgroup (MulAut N), Nat.card (normalizerSylowTwo U) ≤ D) :
    Nat.card {a : (H →* MulAut N) × (I → MulAut N) // A a.1.range ∧
      ∀ i, a.2 i ∈ normalizerSylowTwo a.1.range} ≤
      B * D ^ Nat.card I := by
  classical
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
    DFunLike.coe_injective
  let : Finite (H →* MulAut N) := Finite.of_injective (fun f : H →* MulAut N =>
    (f : H → MulAut N)) DFunLike.coe_injective
  let F := {f : H →* MulAut N // A f.range}
  let X := {a : (H →* MulAut N) × (I → MulAut N) // A a.1.range ∧
    ∀ i, a.2 i ∈ normalizerSylowTwo a.1.range}
  let Y := Σ f : F, I → normalizerSylowTwo f.val.range
  let e (a : X) : Y := ⟨⟨a.val.1, a.property.1⟩,
    fun i => ⟨a.val.2 i, a.property.2 i⟩⟩
  let forget (a : Y) : (H →* MulAut N) × (I → MulAut N) :=
    (a.1.val, fun i => (a.2 i : MulAut N))
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg forget h)
  let : Fintype F := Fintype.ofFinite _
  calc
    Nat.card X ≤ Nat.card Y := Nat.card_le_card_of_injective e he
    _ = ∑ f : F, Nat.card (I → normalizerSylowTwo f.val.range) := Nat.card_sigma
    _ ≤ ∑ _ : F, D ^ Nat.card I := sum_le_sum fun f _ => by
      rw [Nat.card_fun]
      exact Nat.pow_le_pow_left (hR f.val.range) _
    _ = Nat.card F * D ^ Nat.card I := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ hA

theorem gWith_semidirect_twenty_one_kernel_le
    (N H T I : Type) [Group N] [Finite N] [Group H] [Finite H] [Group T] [Finite T] [Finite I]
    (φ : T →* MulAut H) (z : I → T) (hz : Subgroup.closure (Set.range z) = ⊤)
    {n u B : ℕ} (hN : Nat.card N = 2 ^ n) (hH : Nat.card H = 21)
    (hT : IsPGroup 2 T) (hTcard : Nat.card T = 2 ^ u)
    (hA₀ : ∃ A : Subgroup (MulAut N) → Prop, Nat.card {f : H →* MulAut N // A f.range} ≤ B ∧
      ∀ f : H →* MulAut N, ∃ e : MulAut N, A (((MulAut.conj e).toMonoidHom.comp f).range)) :
    gWith (fun E => Nonempty (GroupExtension N E (H ⋊[φ] T)))
      (Nat.card N * Nat.card (H ⋊[φ] T)) ≤
      B * (2 ^ n.choose 2) ^ Nat.card I * (2 ^ n) ^ (u + 1).choose 2 := by
  classical
  obtain ⟨A₀, hA, hrep⟩ := hA₀
  let A (a : (H →* MulAut N) × (I → MulAut N)) : Prop :=
    A₀ a.1.range ∧ ∀ i, a.2 i ∈ normalizerSylowTwo a.1.range
  let R (_ : FiniteGrp.{0}) := True
  have hcover (E : FiniteGrp.{0}) (S : GroupExtension N E (H ⋊[φ] T)) (_ : R E) :
      ∃ (S' : GroupExtension N E (H ⋊[φ] T)) (α : H →* E) (l : I → E),
        (∀ h, S'.rightHom (α h) = inl h) ∧
        (∀ i, S'.rightHom (l i) = inr (z i)) ∧
        (∀ i h, l i * α h = α (φ (z i) h) * l i) ∧
        A (S'.conjAct.comp α, fun i => S'.conjAct (l i)) := by
    obtain ⟨D, K, hK, hLift⟩ :=
      S.exists_semidirectSection_with_complementLift_in_two_subgroup_of_twenty_one hN hH hT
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
    exact ⟨S₂, α, l, D.normalLift_rightHom, fun i => D.complementLift_rightHom (z i),
      fun i => D.commute (z i), hImage ▸ hAct, hImage.symm ▸ hActions⟩
  have hfix (a : (H →* MulAut N) × (I → MulAut N)) (_ : A a) :
      Nat.card {v : N // ∀ h : H, a.1 h v = v} ≤ 2 ^ n :=
    hN ▸ Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hcount := gWith_semidirect_le_of_fixed_relator_cover φ z hz hTcard R A hfix
    (card_action_pairs_le A₀ hA (card_normalizerSylowTwo_le_choose_two_of_binary_order hN)) hcover
  exact (Higman.gWith_le_of_order_cover (Q := fun E => R E ∧
    Nonempty (GroupExtension N E (H ⋊[φ] T))) (fun _ _ h => ⟨trivial, h⟩)).trans hcount

theorem gWith_semidirect_twenty_one_small_kernel_le
    (N H T I : Type) [Group N] [Finite N] [Group H] [Finite H] [Group T] [Finite T] [Finite I]
    (φ : T →* MulAut H) (z : I → T) (hz : Subgroup.closure (Set.range z) = ⊤)
    {n u : ℕ} (hN : Nat.card N = 2 ^ n) (hn : n ≤ 7)
    (hH : Nat.card H = 21) (hT : IsPGroup 2 T) (hTcard : Nat.card T = 2 ^ u) :
    gWith (fun E => Nonempty (GroupExtension N E (H ⋊[φ] T)))
      (Nat.card N * Nat.card (H ⋊[φ] T)) ≤
      27783 * (2 ^ n.choose 2) ^ Nat.card I * (2 ^ n) ^ (u + 1).choose 2 :=
  gWith_semidirect_twenty_one_kernel_le N H T I φ z hz hN hH hT hTcard
    (exists_small_twenty_one_action_range_predicate hN hn hH)

end Erdos1160
