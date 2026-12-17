module

public import Erdos1160.FifteenActionCoverTen
import Erdos1160.FifteenActionCoverNine
public import Erdos1160.OddFifteenAutomorphisms
public import Erdos1160.NormalizerSylowTwo
public import Erdos1160.SemidirectFixedRelatorCount

import Erdos1160.FaithfulFifteenHallAction
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.FifteenSmallActionCover
import all Erdos1160.Order3840SemidirectCoreCount
import Erdos1160.SemidirectGeneratorLifts
import all Erdos1160.SemidirectOddActionCover

/-!
# Core extensions with a faithful action of order fifteen
-/

@[expose] public section

open SemidirectProduct Finset

namespace Erdos1160

namespace OddFifteen

def actionBound (n : ℕ) : ℕ :=
  if n ≤ 9 then 6075 else if n ≤ 10 then 18225 else 3 ^ 9 * 5 ^ 3

theorem action_cover {N H : Type} [Group N] [Finite N] [Group H] [Finite H] {n : ℕ}
    (hN : Nat.card N = 2 ^ n) (hn : n ≤ 14) (hH : Nat.card H = 15) :
    ∃ A : Subgroup (MulAut N) → Prop,
      Nat.card {f : H →* MulAut N // A f.range} ≤ actionBound n ∧
      ∀ f : H →* MulAut N, ∃ a : MulAut N, A (((MulAut.conj a).toMonoidHom.comp f).range) := by
  unfold actionBound
  split
  · exact exists_odd_fifteen_action_range_predicate_le_6075 hN ‹_› hH
  split
  · exact exists_odd_fifteen_action_range_predicate_le_18225 hN ‹_› hH
  exact exists_fifteen_action_cover hH
    (fun S => sylow_bound hN hn (Or.inl rfl) S)
    (fun S => sylow_bound hN hn (Or.inr rfl) S)

/-- The core extension count records at most one normalized
action for each pair of odd generator images, one automorphism for each
complement generator, and a fixed-subgroup value for each triangular relator. -/
theorem semidirect_core_le
    (N H T I : Type) [Group N] [Finite N] [Group H] [Finite H] [Group T] [Finite T] [Finite I]
    (φ : T →* MulAut H) (z : I → T) (hz : Subgroup.closure (Set.range z) = ⊤)
    {a n u D C : ℕ} (hN : Nat.card N = 2 ^ n) (hn₁ : 4 ≤ n) (hn₂ : n ≤ 14)
    (hH : Nat.card H = 15) (hT : IsPGroup 2 T) (hTcard : Nat.card T = 2 ^ u)
    (hsize : Nat.card N * Nat.card (H ⋊[φ] T) = 2 ^ a * 15)
    (hR : ∀ U : Subgroup (MulAut N), Nat.card U = 15 → Nat.card (normalizerSylowTwo U) ≤ D)
    (hfixed : 2 ^ n ≤ 16 * C) :
    gWith (fun E => ¬ HasNormalPrime 3 E ∧ ¬ HasNormalPrime 5 E ∧
      Nonempty (GroupExtension N E (H ⋊[φ] T))) (2 ^ a * 15) ≤
      actionBound n * D ^ Nat.card I * C ^ (u + 1).choose 2 := by
  classical
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
    DFunLike.coe_injective
  obtain ⟨A₀, hA, hrep⟩ := action_cover hN hn₂ hH
  let A (a : (H →* MulAut N) × (I → MulAut N)) : Prop := A₀ a.1.range ∧
    Function.Injective a.1 ∧ ∀ i, a.2 i ∈ normalizerSylowTwo a.1.range
  have hsurj := FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hz
  let word (t : T) := if t = 1 then 1 else Function.surjInv hsurj t
  have h1 : word 1 = 1 := by simp [word]
  have hw (t : T) : FreeGroup.lift z (word t) = t := by
    by_cases h : t = 1 <;> simp [word, h, Function.surjInv_eq]
  let R (E : FiniteGrp.{0}) :=
    Nat.card E = 2 ^ a * 15 ∧ ¬ HasNormalPrime 3 E ∧ ¬ HasNormalPrime 5 E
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
    have h₃ : (Nat.card E).factorization 3 = 1 := by
      rw [hE, Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ (2 : ℕ)), mul_zero, zero_add]
      decide +kernel
    have h₅ : (Nat.card E).factorization 5 = 1 := by
      rw [hE, Nat.factorization_mul (by positivity) (by decide), Finsupp.add_apply,
        Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ (2 : ℕ)), mul_zero, zero_add]
      decide +kernel
    have hfaithful := hall_fifteen_action_injective_of_factorization_one hH h₃ h₅ hthree hfive S₂ D₂
    refine ⟨S₂, α, l, D.normalLift_rightHom, (fun i => D.complementLift_rightHom (z i)),
      (fun i => D.commute (z i)), ?_⟩
    change A₀ (S₂.conjAct.comp α).range ∧ Function.Injective (S₂.conjAct.comp α) ∧
      ∀ i, S₂.conjAct (l i) ∈ normalizerSylowTwo (S₂.conjAct.comp α).range
    rw [hImage]
    exact ⟨hAct, hfaithful, hActions⟩
  have hfix (a) (ha : A a) : Nat.card {x : N // ∀ h : H, a.1 h x = x} ≤ C := by
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) 5 (by rw [hH]; decide)
    have hx' : orderOf (a.1 x) = 5 := (orderOf_injective a.1 ha.2.1 x).trans hx
    let ι (v : {v : N // ∀ h : H, a.1 h v = v}) : {v : N // a.1 x v = v} := ⟨v, v.property x⟩
    have hι : Function.Injective ι := fun _ _ h =>
      Subtype.ext (congrArg (fun v : {v : N // a.1 x v = v} => (v : N)) h)
    have hc := Nat.card_le_card_of_injective ι hι
    apply (hc.trans (card_fixed_order_five_mulAut_le hN (a.1 x) hx')).trans
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 16)
    rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, Nat.add_sub_of_le hn₁]
    exact hfixed
  have hnormalizer (f : H →* MulAut N) (hf : Function.Injective f) :
      Nat.card (normalizerSylowTwo f.range) ≤ D :=
    hR f.range ((Nat.card_congr (MonoidHom.ofInjective hf).symm.toEquiv).trans hH)
  have hcount := gWith_semidirect_le_of_fixed_relator_cover φ z hz hTcard R A hfix
    (card_action_pairs_le_of_range_cover A₀ hA hnormalizer) hcover
  rw [hsize] at hcount
  exact (Higman.gWith_le_of_order_cover (Q := fun E => R E ∧ Nonempty (GroupExtension N E (H ⋊[φ] T)))
    (fun E hE h => ⟨⟨hE, h.1, h.2.1⟩, h.2.2⟩)).trans hcount

end OddFifteen

theorem order30720_semidirect_core_le
    (N H T I : Type) [Group N] [Finite N] [Group H] [Finite H] [Group T] [Finite T] [Finite I]
    (φ : T →* MulAut H) (z : I → T) (hz : Subgroup.closure (Set.range z) = ⊤)
    {n u D C : ℕ} (hN : Nat.card N = 2 ^ n) (hn₁ : 8 ≤ n) (hn₂ : n ≤ 10)
    (hH : Nat.card H = 15) (hT : IsPGroup 2 T) (hTcard : Nat.card T = 2 ^ u)
    (hsize : Nat.card N * Nat.card (H ⋊[φ] T) = 30720)
    (hR : ∀ U : Subgroup (MulAut N), Nat.card U = 15 → Nat.card (normalizerSylowTwo U) ≤ D)
    (hfixed : 2 ^ n ≤ 16 * C) :
    gWith (fun E => ¬ HasNormalPrime 3 E ∧ ¬ HasNormalPrime 5 E ∧
      Nonempty (GroupExtension N E (H ⋊[φ] T))) 30720 ≤
      (if n ≤ 9 then 6075 else 18225) * D ^ Nat.card I * C ^ (u + 1).choose 2 := by
  have h := OddFifteen.semidirect_core_le (a := 11) N H T I φ z hz hN
    (by omega) (by omega) hH hT hTcard hsize hR hfixed
  simpa only [OddFifteen.actionBound, ite_eq_left hn₂,
    show (2 : ℕ) ^ 11 * 15 = 30720 by decide] using h

end Erdos1160

/-- info: 'Erdos1160.order30720_semidirect_core_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order30720_semidirect_core_le
