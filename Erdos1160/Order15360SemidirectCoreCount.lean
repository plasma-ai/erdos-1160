module

public import Erdos1160.FifteenActionCoverNine
public import Erdos1160.NormalizerSylowTwo
public import Erdos1160.SemidirectFixedRelatorCount

import Erdos1160.FaithfulFifteenHallAction
import Erdos1160.FifteenSmallActionCover
import all Erdos1160.Order5120Count
import all Erdos1160.Order2560Count
import all Erdos1160.Order3840SemidirectCoreCount
import Erdos1160.SemidirectGeneratorLifts
import all Erdos1160.SemidirectOddActionCover

/-!
# Core extensions at order 15360 with a faithful action of order fifteen
-/

@[expose] public section

open SemidirectProduct Finset

namespace Erdos1160

/-- The order-15360 core extension count records at most one normalized
action for each pair of odd generator images, one automorphism for each
complement generator, and a fixed-subgroup value for each triangular relator. -/
theorem order15360_semidirect_core_le
    (N H T I : Type) [Group N] [Finite N] [Group H] [Finite H] [Group T] [Finite T] [Finite I]
    (φ : T →* MulAut H) (z : I → T) (hz : Subgroup.closure (Set.range z) = ⊤)
    {n u D C : ℕ} (hN : Nat.card N = 2 ^ n) (hn₁ : 4 ≤ n) (hn₂ : n ≤ 9)
    (hH : Nat.card H = 15) (hT : IsPGroup 2 T) (hTcard : Nat.card T = 2 ^ u)
    (hsize : Nat.card N * Nat.card (H ⋊[φ] T) = 15360)
    (hR : ∀ U : Subgroup (MulAut N), Nat.card U = 15 → Nat.card (normalizerSylowTwo U) ≤ D)
    (hfixed : 2 ^ n ≤ 16 * C) :
    gWith (fun E => ¬ HasNormalPrime 3 E ∧ ¬ HasNormalPrime 5 E ∧
      Nonempty (GroupExtension N E (H ⋊[φ] T))) 15360 ≤
      (if n ≤ 7 then 405 else 6075) * D ^ Nat.card I * C ^ (u + 1).choose 2 := by
  classical
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
    DFunLike.coe_injective
  obtain ⟨A₀, hA, hrep⟩ : ∃ A₀ : Subgroup (MulAut N) → Prop,
      Nat.card {f : H →* MulAut N // A₀ f.range} ≤ (if n ≤ 7 then 405 else 6075) ∧
      ∀ f : H →* MulAut N, ∃ a : MulAut N, A₀ (((MulAut.conj a).toMonoidHom.comp f).range) := by
    by_cases hn : n ≤ 7
    · obtain ⟨A, h, h'⟩ := exists_small_odd_fifteen_action_range_predicate hN hn hH
      exact ⟨A, h.trans (by split_ifs <;> omega), h'⟩
    · simp [hn]
      exact exists_odd_fifteen_action_range_predicate_le_6075 hN (by omega) hH
  let A (a : (H →* MulAut N) × (I → MulAut N)) : Prop := A₀ a.1.range ∧
    Function.Injective a.1 ∧ ∀ i, a.2 i ∈ normalizerSylowTwo a.1.range
  have hsurj := FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hz
  let word (t : T) := if t = 1 then 1 else Function.surjInv hsurj t
  have h1 : word 1 = 1 := by simp [word]
  have hw (t : T) : FreeGroup.lift z (word t) = t := by
    by_cases h : t = 1 <;> simp [word, h, Function.surjInv_eq]
  let R (E : FiniteGrp.{0}) := Nat.card E = 15360 ∧ ¬ HasNormalPrime 3 E ∧ ¬ HasNormalPrime 5 E
  have hcover (E : FiniteGrp.{0}) (S : GroupExtension N E (H ⋊[φ] T)) (h : R E) :
      ∃ (S' : GroupExtension N E (H ⋊[φ] T)) (α : H →* E) (l : I → E),
        (∀ h, S'.rightHom (α h) = inl h) ∧
        (∀ i, S'.rightHom (l i) = inr (z i)) ∧
        (∀ i h, l i * α h = α (φ (z i) h) * l i) ∧
        A (S'.conjAct.comp α, fun i => S'.conjAct (l i)) := by
    obtain ⟨hE, hthree, hfive⟩ := h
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
    refine ⟨S₂, α, l, D.normalLift_rightHom, (fun i => D.complementLift_rightHom (z i)),
      (fun i => D.commute (z i)), ?_⟩
    change A₀ (S₂.conjAct.comp α).range ∧ Function.Injective (S₂.conjAct.comp α) ∧
      ∀ i, S₂.conjAct (l i) ∈ normalizerSylowTwo (S₂.conjAct.comp α).range
    rw [hImage]
    exact ⟨hAct, hfaithful, hActions⟩
  have hfix (a) (ha : A a) : Nat.card {x : N // ∀ h : H, a.1 h x = x} ≤ C := by
    by_cases hn : n ≤ 7
    · have h := hall_fifteen_fixed_card_bound hN hn₁ hn hH a.1 ha.2.1
      exact Nat.le_of_mul_le_mul_left (h.trans hfixed) (by decide)
    · let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
      obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 5 (by rw [hH]; decide)
      have hx' : orderOf (a.1 x) = 5 := (orderOf_injective a.1 ha.2.1 x).trans hx
      let ι (v : {v : N // ∀ h : H, a.1 h v = v}) : {v : N // a.1 x v = v} := ⟨v, v.property x⟩
      have hι : Function.Injective ι := fun _ _ h =>
        Subtype.ext (congrArg (fun v : {v : N // a.1 x v = v} => (v : N)) h)
      have hc := Nat.card_le_card_of_injective ι hι
      rcases (show n = 8 ∨ n = 9 by omega) with rfl | rfl
      · have h := hc.trans (card_fixed_by_order_five_of_order256_le hN (a.1 x) hx')
        norm_num at hfixed
        omega
      · have h := hc.trans (card_fixed_by_order_five_of_order512_le hN (a.1 x) hx')
        norm_num at hfixed
        omega
  have hnormalizer (f : H →* MulAut N) (hf : Function.Injective f) :
      Nat.card (normalizerSylowTwo f.range) ≤ D :=
    hR f.range ((Nat.card_congr (MonoidHom.ofInjective hf).symm.toEquiv).trans hH)
  have hcount := gWith_semidirect_le_of_fixed_relator_cover φ z hz hTcard R A hfix
    (card_action_pairs_le_of_range_cover A₀ hA hnormalizer) hcover
  rw [hsize] at hcount
  exact (Higman.gWith_le_of_order_cover (Q := fun E => R E ∧ Nonempty (GroupExtension N E (H ⋊[φ] T)))
    (fun E hE h => ⟨⟨hE, h.1, h.2.1⟩, h.2.2⟩)).trans hcount

end Erdos1160

/-- info: 'Erdos1160.order15360_semidirect_core_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order15360_semidirect_core_le
