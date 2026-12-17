module

public import Erdos1160.Definitions
public import Erdos1160.FrattiniCoordinates
import Erdos1160.BinaryActionNormalize
import Erdos1160.ElementaryBinaryWordChart
import Erdos1160.ElementaryFrattiniCardFour
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OrderFourAndSix
import Erdos1160.RankSixElementaryCyclicAction
import Erdos1160.SingleActiveExtension
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Rank-eight noncentral Frattini groups of order 1024

The Frattini subgroup is cyclic of order four. After choosing a basis of
its binary quotient, only one lift acts nontrivially on the kernel.
-/

@[expose] public section

open CategoryTheory Finset GroupExtension Subgroup

namespace Erdos1160

private abbrev RankEightBinaryQuotient := Multiplicative (Fin 8 → ZMod 2)

private def RankEightOneActiveChart (N : Type) [CommGroup N] (α : MulAut N) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N P RankEightBinaryQuotient) (x : Fin 8 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧
    S.conjAct (x 0) = α ∧ ∀ i ≠ 0, S.conjAct (x i) = 1

private theorem rankEightBinaryQuotient_square (q : RankEightBinaryQuotient) : q ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • Multiplicative.toAdd q) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

private theorem gWith_single_active_eight_lifts_le {N Q : Type} [CommGroup N] [CommGroup Q] [Finite N]
    (P : FiniteGrp.{0} → Prop) (n : ℕ) (hN : Nat.card N = 4) (α : MulAut N) (hα : α ≠ 1)
    (hQ : ∀ q : Q, q ^ 2 = 1)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N E Q) (x : Fin 8 → E),
        Function.Bijective (elementaryExtensionWord S x) ∧
        S.conjAct (x 0) = α ∧ ∀ i ≠ 0, S.conjAct (x i) = 1) :
    gWith P n ≤ 2 ^ 50 := by
  let Fixed : Set N := {z | α z = z}
  let A (i : Fin 8) : Set N := if i = 0 then Fixed else Set.univ
  let B (p : ElementarySwapPosition (Fin 8)) : Set N := if p.val.1 = 0 then Set.univ else Fixed
  let action (i : Fin 8) : MulAut N := if i = 0 then α else 1
  have hchart := gWith_elementary_extension_chart_le P n action A B (by
    intro E hE hPE
    obtain ⟨S, x, hbij, hactive, hpassive⟩ := hP E hE hPE
    refine ⟨S, x, hbij, fun i => ?_, fun i => ?_, fun p => ?_⟩
    · by_cases hi : i = 0
      · simpa [action, hi] using hactive
      · simpa [action, hi] using hpassive i hi
    · have hk : x i ^ 2 ∈ S.rightHom.ker := by
        change S.rightHom (x i ^ 2) = 1
        rw [map_pow, hQ]
      obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
      by_cases hi : i = 0
      · subst i
        have ha' := fixed_square_of_active_lift S (x 0) a ha.symm
        rw [hactive] at ha'
        exact ⟨⟨a, by simp [A, Fixed, ha']⟩, ha.symm⟩
      · exact ⟨⟨a, by simp [A, hi]⟩, ha.symm⟩
    · let y := x p.val.1
      let z := x p.val.2
      have hk : z * y * (y * z)⁻¹ ∈ S.rightHom.ker := by
        change S.rightHom (z * y * (y * z)⁻¹) = 1
        simp only [map_mul, map_inv]
        rw [mul_comm (S.rightHom z) (S.rightHom y), mul_inv_cancel]
      obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
      have hb' : z * y = S.inl b * (y * z) := by
        rw [hb, inv_mul_cancel_right]
      by_cases hi : p.val.1 = 0
      · exact ⟨⟨b, by simp [B, hi]⟩, hb'⟩
      · have hj : p.val.2 ≠ 0 :=
          ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
        have hfix := fixed_swap_of_passive_lifts S (x 0) y z (hpassive _ hi) (hpassive _ hj) b hb'
        rw [hactive] at hfix
        exact ⟨⟨b, by simp [B, Fixed, hi, hfix]⟩, hb'⟩)
  let aBudget (i : Fin 8) : ℕ := if i = 0 then 2 else 4
  let bBudget (p : ElementarySwapPosition (Fin 8)) : ℕ := if p.val.1 = 0 then 4 else 2
  have hfixed : Nat.card Fixed ≤ 2 := card_fixed_automorphism_order_four_le hN α hα
  have hA (i : Fin 8) : Nat.card (A i) ≤ aBudget i := by
    by_cases hi : i = 0
    · simpa only [A, aBudget, ite_eq_left hi] using hfixed
    · simp [A, aBudget, hi, hN]
  have hB (p : ElementarySwapPosition (Fin 8)) : Nat.card (B p) ≤ bBudget p := by
    by_cases hp : p.val.1 = 0
    · simp [B, bBudget, hp, hN]
    · simpa only [B, bBudget, ite_eq_right hp] using hfixed
  exact hchart.trans ((Nat.mul_le_mul
    (prod_le_prod fun i _ => hA i) (prod_le_prod fun p _ => hB p)).trans (by decide +kernel))

private theorem rank_eight_frattini_action_range_card {N : Type} [CommGroup N] [Finite N]
    (hN : Nat.card N = 4) (P : FiniteGrp.{0})
    (S : GroupExtension N P RankEightBinaryQuotient)
    (hk : S.rightHom.ker = frattini P) (hn : ¬ frattini P ≤ center P) :
    Nat.card S.quotientActionOfCommKernel.range = 2 := by
  let φ := S.quotientActionOfCommKernel
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  have hQ : Nat.card RankEightBinaryQuotient = 2 ^ 8 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have h₂ : Nat.card φ.range ∣ 2 ^ 8 :=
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

private abbrev RankEightCyclicFourKernel := Multiplicative (ZMod 4)

private theorem order1024_rank_eight_one_active_chart_cover (P : FiniteGrp.{0})
    (hP : Nat.card P = 1024) (hr : Group.rank P = 8) (hn : ¬ frattini P ≤ center P) :
    ∃ α : MulAut RankEightCyclicFourKernel, α ≠ 1 ∧ α ^ 2 = 1 ∧
      RankEightOneActiveChart RankEightCyclicFourKernel α P := by
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
  have hkernel : Nat.card (frattini P) = 4 := by
    have h := (frattini P).card_mul_index
    rw [index_eq_card, card_frattini_quotient_two_pow_rank hp, hr, hP] at h
    omega
  obtain ⟨u⟩ : Nonempty ((frattini P) ≃* RankEightCyclicFourKernel) := by
    rcases order_four_models (frattini P) hkernel with h | h
    · exact h
    · obtain ⟨e⟩ := h
      have hs : ∀ z : Multiplicative (ZMod 2 × ZMod 2), z ^ 2 = 1 := by
        decide +kernel
      exact (hn (frattini_le_center_of_elementary_card_four hp hkernel (fun x => by
        apply e.injective
        rw [map_pow, hs, map_one]))).elim
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* RankEightBinaryQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 8 → ZMod 2)
    rw [← hr]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hk : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  let φ := S.quotientActionOfCommKernel
  have hC : Nat.card RankEightCyclicFourKernel = 4 := by simp [RankEightCyclicFourKernel]
  have hφ : Nat.card φ.range = 2 := rank_eight_frattini_action_range_card hC P S hk hn
  obtain ⟨w, α, hα, ha2, hfirst, hrest⟩ := exists_single_active_binary_action 7 φ hφ
  choose x hx using fun i : Fin 8 => S.rightHom_surjective (w (Multiplicative.ofAdd (Pi.single i 1)))
  let T := remarkExtensionQuotient S w.symm
  have hT (i : Fin 8) : T.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1) := by
    change w.symm (S.rightHom (x i)) = _
    rw [hx i, w.symm_apply_apply]
  have hact (i : Fin 8) :
      T.conjAct (x i) = φ (w (Multiplicative.ofAdd (Pi.single i 1))) := by
    rw [remarkExtensionQuotient_conjAct, S.conjAct_eq_quotientActionOfCommKernel_comp]
    change φ (S.rightHom (x i)) = _
    rw [hx i]
  exact ⟨α, hα, ha2, T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hT,
    (hact 0).trans hfirst, fun i hi => (hact i).trans (hrest i hi)⟩

/-- At most `2 ^ 50` groups of order 1024 have rank eight and noncentral Frattini subgroup. -/
theorem order1024_rank_eight_noncentral_frattini_classes_le :
    gWith (fun P => Group.rank P = 8 ∧ ¬ frattini P ≤ center P) 1024 ≤ 2 ^ 50 := by
  have hC : Nat.card RankEightCyclicFourKernel = 4 := by simp [RankEightCyclicFourKernel]
  have hAut : Nat.card (MulAut RankEightCyclicFourKernel) = 2 := by
    rw [IsCyclic.card_mulAut, hC]
    decide
  obtain ⟨α, hα, huniq⟩ := (Nat.card_eq_two_iff' (1 : MulAut RankEightCyclicFourKernel)).mp hAut
  refine (Higman.gWith_le_of_order_cover (Q := RankEightOneActiveChart RankEightCyclicFourKernel α)
    ?_).trans (gWith_single_active_eight_lifts_le _ _ hC α hα rankEightBinaryQuotient_square
      (fun _ _ h => h))
  rintro P hP ⟨hr, hn⟩
  obtain ⟨β, hβ, _, hc⟩ := order1024_rank_eight_one_active_chart_cover P hP hr hn
  exact huniq β hβ ▸ hc

end Erdos1160

/-- info: 'Erdos1160.order1024_rank_eight_noncentral_frattini_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_eight_noncentral_frattini_classes_le
