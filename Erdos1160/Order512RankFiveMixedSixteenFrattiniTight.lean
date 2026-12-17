module

public import Erdos1160.Order512RankFiveMixedSixteenFrattini
import all Erdos1160.RankFiveMixedSixteenChartCount
import all Erdos1160.RankFiveMixedSixteenChartData
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# One representative for two conjugate mixed action rows
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

local instance mixedSixteenConjugacyFintype : Fintype MixedAbelianKernelSixteen :=
  inferInstanceAs (Fintype (ZMod 8 × ZMod 2))

local instance mixedSixteenConjugacyDecidableEq : DecidableEq MixedAbelianKernelSixteen :=
  inferInstanceAs (DecidableEq (ZMod 8 × ZMod 2))

private theorem mixedSixteen_high_budget_rows_conj (i : Fin 5) :
    MulAut.conj (mixedSixteenAut 1) (mixedSixteenAut (mixedSixteenChartRow 4 i)) =
      mixedSixteenAut (mixedSixteenChartRow 0 i) := by
  apply MulEquiv.ext
  intro a
  simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply]
  exact (by decide +kernel : ∀ (j : Fin 5) (z : MixedAbelianKernelSixteen),
    mixedSixteenMap 1 (mixedSixteenMap (mixedSixteenChartRow 4 j) (mixedSixteenMap 1 z)) =
      mixedSixteenMap (mixedSixteenChartRow 0 j) z) i a

private theorem mixedSixteen_chart_four_to_zero {P : FiniteGrp.{0}} :
    RankFiveMixedSixteenChart 4 P → RankFiveMixedSixteenChart 0 P := by
  rintro ⟨S, x, hword, ha⟩
  let e := mixedSixteenAut 1
  let T := changeKernel e.symm S
  let w : MixedAbelianKernelSixteen × OrderedExtensionWords (Fin 5) ≃
      MixedAbelianKernelSixteen × OrderedExtensionWords (Fin 5) :=
    Equiv.prodCongr e.symm.toEquiv (Equiv.refl _)
  have htw : Function.Bijective (elementaryExtensionWord T x) :=
    show Function.Bijective ((elementaryExtensionWord S x) ∘ w) from hword.comp w.bijective
  have hact (p : P) : T.conjAct p = MulAut.conj e (S.conjAct p) := by
    apply MulEquiv.ext
    intro a
    apply T.inl_injective
    rw [T.inl_conjAct_comm]
    change p * S.inl (e.symm a) * p⁻¹ =
      S.inl (e.symm ((MulAut.conj e) (S.conjAct p) a))
    simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply, e.symm_apply_apply]
    exact (S.inl_conjAct_comm (e := p) (n := e.symm a)).symm
  refine ⟨T, x, htw, fun i => ?_⟩
  rw [hact, ha]
  exact mixedSixteen_high_budget_rows_conj i

private abbrev MixedSixteenReducedRows := {i : Fin 15 // i ≠ 4}

/-- The equal conjugacy classes of two marked actions reduce the mixed
abelian Frattini family to forty bits of chart data. -/
theorem order512_rank_five_mixed_sixteen_noncentral_frattini_tight_le :
    gWith RankFiveMixedSixteenNoncentralFrattini 512 ≤ 2 ^ 40 := by
  let F (i : MixedSixteenReducedRows) := RankFiveMixedSixteenChart i.val
  have hcover : ∀ P : FiniteGrp.{0}, Nat.card P = 512 →
      RankFiveMixedSixteenNoncentralFrattini P → ∃ i : MixedSixteenReducedRows, F i P := by
    rintro P hP ⟨hr, hK, hn⟩
    obtain ⟨i, h⟩ := rank_five_mixed_sixteen_action_chart_cover P hP hr hK hn
    by_cases hi : i = 4
    · subst i
      exact ⟨⟨0, by decide⟩, mixedSixteen_chart_four_to_zero h⟩
    · exact ⟨⟨i, hi⟩, h⟩
  refine (Higman.gWith_le_sum_of_order_cover F hcover).trans ?_
  calc
    _ ≤ ∑ i : MixedSixteenReducedRows, mixedSixteenChartBudget i.val :=
      Finset.sum_le_sum fun i _ => rank_five_mixed_sixteen_chart_classes_le i.val
    _ ≤ _ := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.order512_rank_five_mixed_sixteen_noncentral_frattini_tight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_rank_five_mixed_sixteen_noncentral_frattini_tight_le
