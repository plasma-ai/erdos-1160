module

public import Erdos1160.RankSixElementaryCyclicAction

import all Erdos1160.CoupledNormalizedActiveExtension
import Erdos1160.ElementaryFrattiniCardFour
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OrderFourAndSix
import Erdos1160.OrderFourInvolutionConjugacy

/-!
# Noncentral Frattini groups of order 256 and rank six

Their Frattini subgroup is cyclic of order four. The nontrivial action
can be arranged on one lift, and the remaining lifts can be normalized.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

private theorem normalized_rank_six_order_four_chart_le {N : Type} [CommGroup N]
    [Finite N] (hN : Nat.card N = 4) (α : MulAut N) (hα : α ≠ 1) (hα₂ : α ^ 2 = 1)
    (n : ℕ) : gWith (RankSixOneActiveChart N α) n ≤ 2 ^ 21 := by
  let R := activeSwapRepresentatives α hα₂
  have hfixed := card_fixed_automorphism_order_four_le hN α hα
  have hnorm : Nat.card (activeNorm α).ker ≤ 2 * 2 := by
    have h := Nat.card_le_card_of_injective
      (fun z : (activeNorm α).ker => z.val) Subtype.val_injective
    simpa only [hN] using h
  have hreps : Nat.card R ≤ 2 :=
    card_activeSwapRepresentatives_of_norm_ker_le α hα hα₂ 2 hnorm
  have hpair : Nat.card (RestrictedActivePair α R) ≤ 4 :=
    (card_restrictedActivePair_le α R).trans (Nat.mul_le_mul hreps hfixed)
  suffices h : gWith (RankSixOneActiveChart N α) n ≤ 2 * (4 ^ 5 * 2 ^ 10) from h
  apply gWith_coupled_restricted_active_six_lifts_le _ _ 2 4 α R hfixed hpair
    rankSixBinaryQuotient_square
  rintro P _ ⟨S, x, hword, ha, hp⟩
  obtain ⟨y, hword', h0, hp', hs⟩ :=
    exists_normalized_elementary_lifts S x α hα₂ rankSixBinaryQuotient_square hword ha hp
  exact ⟨S, y, hword', h0 ▸ ha, hp', hs⟩

private theorem rank_six_frattini_action_range_card {N : Type} [CommGroup N] [Finite N]
    (hN : Nat.card N = 4) (P : FiniteGrp.{0})
    (S : GroupExtension N P RankSixBinaryQuotient)
    (hk : S.rightHom.ker = frattini P) (hn : ¬ frattini P ≤ center P) :
    Nat.card S.quotientActionOfCommKernel.range = 2 := by
  let φ := S.quotientActionOfCommKernel
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  have hQ : Nat.card RankSixBinaryQuotient = 2 ^ 6 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have h₂ : Nat.card φ.range ∣ 2 ^ 6 :=
    hQ ▸ card_dvd_of_surjective φ.rangeRestrict_surjective
  have h₆ : Nat.card φ.range ∣ 6 :=
    φ.range.card_subgroup_dvd_card.trans (card_mulAut_order_four_dvd_six hN)
  have hd : Nat.card φ.range ∣ 2 := Nat.dvd_gcd h₆ h₂
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h₁ | h₂'
  · have hc : (centralizer (frattini P : Set P)).index = 1 := by
      change Nat.card S.quotientActionOfCommKernel.range = 1 at h₁
      rwa [card_extension_commKernel_action_range, S.range_inl_eq_ker_rightHom, hk] at h₁
    have ht : centralizer (frattini P : Set P) = ⊤ := index_eq_one.mp hc
    exact (hn fun x hx => mem_center_iff.mpr fun y =>
      ((mem_centralizer_iff.mp (ht ▸ mem_top y)) x hx).symm).elim
  · exact h₂'

private abbrev CyclicFourKernel := Multiplicative (ZMod 4)

private theorem order256_rank_six_one_active_chart_cover (P : FiniteGrp.{0})
    (hP : Nat.card P = 256) (hr : Group.rank P = 6) (hn : ¬ frattini P ≤ center P) :
    ∃ α : MulAut CyclicFourKernel, α ≠ 1 ∧ α ^ 2 = 1 ∧
      RankSixOneActiveChart CyclicFourKernel α P := by
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 8) hP
  have hkernel : Nat.card (frattini P) = 4 := by
    have h := (frattini P).card_mul_index
    rw [index_eq_card, card_frattini_quotient_two_pow_rank hp, hr, hP] at h
    omega
  obtain ⟨u⟩ : Nonempty ((frattini P) ≃* CyclicFourKernel) := by
    rcases order_four_models (frattini P) hkernel with h | h
    · exact h
    · obtain ⟨e⟩ := h
      have hs : ∀ z : Multiplicative (ZMod 2 × ZMod 2), z ^ 2 = 1 := by
        decide +kernel
      exact (hn (frattini_le_center_of_elementary_card_four hp hkernel (fun x => by
        apply e.injective
        rw [map_pow, hs, map_one]))).elim
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* RankSixBinaryQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 6 → ZMod 2)
    rw [← hr]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hk : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  let φ := S.quotientActionOfCommKernel
  have hC : Nat.card CyclicFourKernel = 4 := by simp [CyclicFourKernel]
  have hφ : Nat.card φ.range = 2 := rank_six_frattini_action_range_card hC P S hk hn
  obtain ⟨w, α, hα, ha2, hfirst, hrest⟩ := exists_single_active_binary_action 5 φ hφ
  choose x hx using fun i : Fin 6 => S.rightHom_surjective (w (Multiplicative.ofAdd (Pi.single i 1)))
  let T := remarkExtensionQuotient S w.symm
  have hT (i : Fin 6) : T.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1) := by
    change w.symm (S.rightHom (x i)) = _
    rw [hx i, w.symm_apply_apply]
  have hact (i : Fin 6) :
      T.conjAct (x i) = φ (w (Multiplicative.ofAdd (Pi.single i 1))) := by
    rw [remarkExtensionQuotient_conjAct, S.conjAct_eq_quotientActionOfCommKernel_comp]
    change φ (S.rightHom (x i)) = _
    rw [hx i]
  exact ⟨α, hα, ha2, T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hT,
    (hact 0).trans hfirst, fun i hi => (hact i).trans (hrest i hi)⟩

/-- The noncentral rank-six Frattini family at order 256 has at most
twenty-one bits of normalized chart data. -/
theorem order256_rank_six_noncentral_frattini_classes_le :
    gWith (fun P => Group.rank P = 6 ∧ ¬ frattini P ≤ center P) 256 ≤ 2 ^ 21 := by
  let α := MulEquiv.inv CyclicFourKernel
  have hα : α ≠ 1 := by
    intro h
    have he := congrArg (fun a : MulAut CyclicFourKernel =>
      a (Multiplicative.ofAdd (1 : ZMod 4))) h
    exact (by decide : (Multiplicative.ofAdd (1 : ZMod 4))⁻¹ ≠
      Multiplicative.ofAdd (1 : ZMod 4)) he
  have hα₂ : α ^ 2 = 1 := by
    ext x
    rw [pow_two, MulAut.mul_apply]
    exact inv_inv x
  have hC : Nat.card CyclicFourKernel = 4 := by simp [CyclicFourKernel]
  refine (Higman.gWith_le_of_order_cover (Q := RankSixOneActiveChart CyclicFourKernel α)
    ?_).trans (normalized_rank_six_order_four_chart_le hC α hα hα₂ 256)
  rintro P hP ⟨hr, hn⟩
  obtain ⟨β, hβ, hβ₂, hc⟩ := order256_rank_six_one_active_chart_cover P hP hr hn
  obtain ⟨q, hq⟩ := isConj_iff.mp (isConj_nonidentity_involutive_mulAut_order_four hC hβ hα hβ₂ hα₂)
  exact (show MulAut.conj q β = α from hq) ▸ rankSixOneActiveChart_conj q hc

end Erdos1160

/-- info: 'Erdos1160.order256_rank_six_noncentral_frattini_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order256_rank_six_noncentral_frattini_classes_le
