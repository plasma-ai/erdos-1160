module

public import Erdos1160.MarkedBinaryExtensionLifts
public import Erdos1160.Order256RankFiveMixedAbelianFrattini

import all Erdos1160.Order256RankFiveMixedAbelianFrattini
import all Erdos1160.RankFiveMixedAbelianCharts
import all Erdos1160.Order1536RankSixMixedAbelianActionRange
import Erdos1160.FrattiniQuotientStructure

/-!
# Character markings on the rank-five mixed Frattini charts

A binary character factors through the Frattini quotient. Its normalized
values distinguish at most three labels for one active lift and five
labels for two active lifts.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

/-- An ordered chart for the mixed abelian Frattini kernel together with
normalized values of a binary character on the quotient lifts. -/
def RankFiveMarkedMixedAbelianChart (P : FiniteGrp.{0}) (χ : P →* Multiplicative (ZMod 2))
    (k : Fin 5) (action : Fin 5 → MulAut MixedAbelianKernelEight) : Prop :=
  ∃ (S : GroupExtension MixedAbelianKernelEight P RankFiveMixedBinaryQuotient) (x : Fin 5 → P)
    (mark : (Fin k.val → ZMod 2) ⊕ Unit),
    Function.Bijective (elementaryExtensionWord S x) ∧
    (∀ z, χ (S.inl z) = 1) ∧ (∀ i, S.conjAct (x i) = action i) ∧
    ∀ i, χ (x i) = Multiplicative.ofAdd (markedBinaryCharacterValues k mark i)

private theorem exists_rank_five_mixed_frattini_extension (P : FiniteGrp.{0}) (hP : Nat.card P = 256)
    (hrank : Group.rank P = 5) (hK : Nonempty ((frattini P) ≃* MixedAbelianKernelEight)) :
    ∃ S : GroupExtension MixedAbelianKernelEight P RankFiveMixedBinaryQuotient,
      S.rightHom.ker = frattini P := by
  obtain ⟨u⟩ := hK
  obtain ⟨v⟩ := frattini_binary_coordinates (IsPGroup.of_card (n := 8) hP)
  let e : (P ⧸ frattini P) ≃* RankFiveMixedBinaryQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 5 → ZMod 2)
    rw [← hrank]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  refine ⟨S, ?_⟩
  change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
  rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']

private theorem mark_rank_five_mixed_action {P : FiniteGrp.{0}} (hP : Nat.card P = 256)
    (χ : P →* Multiplicative (ZMod 2)) (k : Fin 5)
    (S : GroupExtension MixedAbelianKernelEight P RankFiveMixedBinaryQuotient)
    (hS : S.rightHom.ker = frattini P)
    (w : RankFiveMixedBinaryQuotient ≃* RankFiveMixedBinaryQuotient)
    (action : Fin 5 → MulAut MixedAbelianKernelEight)
    (hact : ∀ i, S.quotientActionOfCommKernel (w (mixedFiveBasis i)) = action i)
    (hpassive : ∀ i, k ≤ i → action i = 1) :
    RankFiveMarkedMixedAbelianChart P χ k action := by
  let T := remarkExtensionQuotient S w.symm
  have hT : T.rightHom.ker = frattini P := by
    change (w.symm.toMonoidHom.comp S.rightHom).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ w.symm.injective, hS]
  have hχ : T.rightHom.ker ≤ χ.ker := by
    rw [hT, ← exponentTwoLayer_top_eq_frattini (IsPGroup.of_card (n := 8) hP)]
    exact exponentTwoLayer_top_le_ker χ (fun _ _ => Commute.all _ _)
      (fun x => (by decide : ∀ z : Multiplicative (ZMod 2), z ^ 2 = 1) (χ x))
  let ψ := T.rightHom.liftOfSurjective T.rightHom_surjective ⟨χ, hχ⟩
  have hψ (y : P) : ψ (T.rightHom y) = χ y := by
    simp only [ψ, MonoidHom.liftOfSurjective, MonoidHom.liftOfRightInverse_comp_apply]
  have hφ (q : RankFiveMixedBinaryQuotient) :
      T.quotientActionOfCommKernel q = S.quotientActionOfCommKernel (w q) := by
    obtain ⟨y, hy⟩ := T.rightHom_surjective q
    have hy' : S.rightHom y = w q := by
      change w.symm (S.rightHom y) = q at hy
      exact (w.apply_symm_apply (S.rightHom y)).symm.trans (congrArg w hy)
    calc
      _ = T.conjAct y := by
        rw [T.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hy]
      _ = S.conjAct y := congrArg (fun f : P →* MulAut MixedAbelianKernelEight => f y)
        (remarkExtensionQuotient_conjAct S w.symm)
      _ = _ := by rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hy']
  obtain ⟨U, x, mark, hb, ht, hα, hm⟩ := exists_marked_binary_extension_lifts T k ψ (by
    intro i hi
    rw [hφ, hact, hpassive i hi])
  refine ⟨U, x, mark, hb, fun z => ?_, fun i => ?_, fun i => ?_⟩
  · simpa only [hψ] using ht z
  · exact (hα i).trans ((hφ (mixedFiveBasis i)).trans (hact i))
  · simpa only [hψ] using hm i

private theorem rankFiveMarkedMixedAbelianChart_conj {P : FiniteGrp.{0}}
    {χ : P →* Multiplicative (ZMod 2)} {k : Fin 5}
    {action : Fin 5 → MulAut MixedAbelianKernelEight} (e : MulAut MixedAbelianKernelEight)
    (h : RankFiveMarkedMixedAbelianChart P χ k action) :
    RankFiveMarkedMixedAbelianChart P χ k (fun i => MulAut.conj e (action i)) := by
  obtain ⟨S, x, mark, hword, hker, ha, hm⟩ := h
  let T := changeKernel e.symm S
  let w : MixedAbelianKernelEight × OrderedExtensionWords (Fin 5) ≃
      MixedAbelianKernelEight × OrderedExtensionWords (Fin 5) :=
    Equiv.prodCongr e.symm.toEquiv (Equiv.refl _)
  have htw : Function.Bijective (elementaryExtensionWord T x) :=
    show Function.Bijective ((elementaryExtensionWord S x) ∘ w) from hword.comp w.bijective
  have hact (p : P) : T.conjAct p = MulAut.conj e (S.conjAct p) := by
    ext a : 1
    apply T.inl_injective
    rw [T.inl_conjAct_comm]
    change p * S.inl (e.symm a) * p⁻¹ = S.inl (e.symm ((MulAut.conj e) (S.conjAct p) a))
    simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply, e.symm_apply_apply]
    exact (S.inl_conjAct_comm (e := p) (n := e.symm a)).symm
  exact ⟨T, x, mark, htw, fun z => hker (e.symm z),
    fun i => (hact (x i)).trans (congrArg (MulAut.conj e) (ha i)), hm⟩

/-- The marked action with one active lift. -/
def rankFiveMixedOneActiveAction (α : MulAut MixedAbelianKernelEight) (i : Fin 5) :
    MulAut MixedAbelianKernelEight := if i = 0 then α else 1

/-- The marked action with active inversion and shear lifts. -/
def rankFiveMixedTwoActiveAction (i : Fin 5) : MulAut MixedAbelianKernelEight :=
  if i = 0 then mixedAbelianEightAut 4 else if i = 1 then mixedAbelianEightAut 2 else 1

private theorem rank_five_marked_mixed_index_two (P : FiniteGrp.{0}) (hP : Nat.card P = 256)
    (χ : P →* Multiplicative (ZMod 2)) (h : RankFiveMixedAbelianFrattiniIndexTwo P) :
    ∃ i : Fin 2, RankFiveMarkedMixedAbelianChart P χ 1
      (rankFiveMixedOneActiveAction (mixedAbelianEightInvolutionRep i.succ)) := by
  obtain ⟨hr, hK, hi⟩ := h
  obtain ⟨S, hS⟩ := exists_rank_five_mixed_frattini_extension P hP hr hK
  have hφ : Nat.card S.quotientActionOfCommKernel.range = 2 := by
    rw [card_extension_commKernel_action_range, S.range_inl_eq_ker_rightHom, hS]
    exact hi
  obtain ⟨w, α, hα, _, hfirst, hrest⟩ := exists_single_active_binary_action 4 S.quotientActionOfCommKernel hφ
  have hchart : RankFiveMarkedMixedAbelianChart P χ 1 (rankFiveMixedOneActiveAction α) :=
    mark_rank_five_mixed_action hP χ 1 S hS w _ (fun i => by
      by_cases h : i = 0
      · subst i
        exact hfirst
      · simpa only [rankFiveMixedOneActiveAction, ite_eq_right h] using hrest i h)
      (fun i hi => by
        have h : i ≠ 0 := by omega
        simp [rankFiveMixedOneActiveAction, h])
  obtain ⟨x, hx⟩ := S.rightHom_surjective (w (mixedFiveBasis 0))
  obtain ⟨j, hj, hact⟩ := mixed_abelian_frattini_rank_five_action_indices
    (IsPGroup.of_card (n := 8) hP) S hS x
  rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx, hfirst] at hact
  rcases hj with rfl | rfl | rfl | rfl
  · exact (hα (hact.trans mixedAbelianEightAut_zero)).elim
  · refine ⟨0, ?_⟩
    change RankFiveMarkedMixedAbelianChart P χ 1 (rankFiveMixedOneActiveAction (mixedAbelianEightAut 2))
    rwa [← hact]
  · refine ⟨1, ?_⟩
    change RankFiveMarkedMixedAbelianChart P χ 1 (rankFiveMixedOneActiveAction (mixedAbelianEightAut 4))
    rwa [← hact]
  · have hc := rankFiveMarkedMixedAbelianChart_conj (mixedAbelianEightAut 1) hchart
    have he : (fun i => (MulAut.conj (mixedAbelianEightAut 1)) (rankFiveMixedOneActiveAction α i)) =
        rankFiveMixedOneActiveAction (mixedAbelianEightInvolutionRep ((0 : Fin 2).succ)) := by
      funext i
      by_cases h : i = 0
      · subst i
        change (MulAut.conj (mixedAbelianEightAut 1)) α = mixedAbelianEightAut 2
        rw [hact, mixedAbelianEight_shear_conj]
        rfl
      · simp [rankFiveMixedOneActiveAction, h]
    exact ⟨0, he ▸ hc⟩

private theorem rank_five_marked_mixed_index_four (P : FiniteGrp.{0}) (hP : Nat.card P = 256)
    (χ : P →* Multiplicative (ZMod 2)) (h : RankFiveMixedAbelianFrattiniIndexFour P) :
    RankFiveMarkedMixedAbelianChart P χ 2 rankFiveMixedTwoActiveAction := by
  obtain ⟨hr, hK, hi⟩ := h
  obtain ⟨S, hS⟩ := exists_rank_five_mixed_frattini_extension P hP hr hK
  have hφ : Nat.card S.quotientActionOfCommKernel.range = 4 := by
    rw [card_extension_commKernel_action_range, S.range_inl_eq_ker_rightHom, hS]
    exact hi
  obtain ⟨w, hfirst, hsecond, hrest⟩ :=
    mixedAbelianAction_rank_five_coordinates (IsPGroup.of_card (n := 8) hP) S hS hφ
  refine mark_rank_five_mixed_action hP χ 2 S hS w rankFiveMixedTwoActiveAction ?_ ?_
  · intro i
    by_cases h₀ : i = 0
    · subst i
      exact hfirst
    · by_cases h₁ : i = 1
      · subst i
        exact hsecond
      · simpa only [rankFiveMixedTwoActiveAction, ite_eq_right h₀, ite_eq_right h₁] using hrest i h₀ h₁
  · intro i hi
    have h₀ : i ≠ 0 := by omega
    have h₁ : i ≠ 1 := by omega
    simp [rankFiveMixedTwoActiveAction, h₀, h₁]

/-- A rank-five group with the noncentral mixed Frattini kernel and a
binary character admits one of the three marked action charts. -/
theorem rank_five_marked_mixed_abelian_frattini_cover (P : FiniteGrp.{0}) (hP : Nat.card P = 256)
    (hrank : Group.rank P = 5) (hK : Nonempty ((frattini P) ≃* MixedAbelianKernelEight))
    (hn : ¬ frattini P ≤ center P) (χ : P →* Multiplicative (ZMod 2)) :
    (∃ i : Fin 2, RankFiveMarkedMixedAbelianChart P χ 1
      (rankFiveMixedOneActiveAction (mixedAbelianEightInvolutionRep i.succ))) ∨
    RankFiveMarkedMixedAbelianChart P χ 2 rankFiveMixedTwoActiveAction := by
  rcases rank_five_mixed_abelian_frattini_noncentral_index P hP hrank hK hn with h | h
  · exact Or.inl (rank_five_marked_mixed_index_two P hP χ h)
  · exact Or.inr (rank_five_marked_mixed_index_four P hP χ h)

end Erdos1160

/-- info: 'Erdos1160.rank_five_marked_mixed_abelian_frattini_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_five_marked_mixed_abelian_frattini_cover
