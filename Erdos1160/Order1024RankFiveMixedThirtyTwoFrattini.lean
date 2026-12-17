module

public import Erdos1160.RankFiveMixedThirtyTwoAction

import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.NormalizedElementaryActiveExtension
import all Erdos1160.RankFiveMixedThirtyTwoAction

/-!
# The rank-five cyclic sixteen times cyclic two Frattini count

Normalize swaps against the first active lift. Swaps between passive lifts
are fixed by every action and have order dividing two.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

local notation "N" => MixedAbelianKernelThirtyTwo
local notation "Q" => RankFiveMixedBinaryQuotient

local instance : Fintype N := inferInstanceAs (Fintype (ZMod 16 × ZMod 2))
local instance : DecidableEq N := inferInstanceAs (DecidableEq (ZMod 16 × ZMod 2))

private abbrev activeIn (j : Fin 15) (i : Fin 5) : Prop := i.val < mixedSixteenChartRank j

private def mixedThirtyTwoSwapLimit (i : Fin 8) : ℕ := ![16, 8, 2, 2, 8, 8, 2, 2] i

private theorem mixedThirtyTwo_first_swap_normalization : ∀ (j : Fin 15) (b : N),
    ∃ c : N, (c * (mixedThirtyTwoMap (mixedThirtyTwoChartIndex j 0) c)⁻¹ * b).toAdd.1.val <
      mixedThirtyTwoSwapLimit (mixedThirtyTwoChartIndex j 0) := by
  decide +kernel

private def activePassiveSwap (j : Fin 15) (i : Fin 5) (b : N) : Prop :=
  b * mixedThirtyTwoMap (mixedThirtyTwoChartIndex j i) b = 1 ∧
    (i = 0 → b.toAdd.1.val < mixedThirtyTwoSwapLimit (mixedThirtyTwoChartIndex j i))

private instance (j : Fin 15) (i : Fin 5) (b : N) : Decidable (activePassiveSwap j i b) := by
  unfold activePassiveSwap
  infer_instance

private def mixedThirtyTwoSquareData (j : Fin 15) (i : Fin 5) (a : N) : Prop :=
  activeIn j i → mixedThirtyTwoMap (mixedThirtyTwoChartIndex j i) a = a

private instance (j : Fin 15) (i : Fin 5) (a : N) : Decidable (mixedThirtyTwoSquareData j i a) := by
  unfold mixedThirtyTwoSquareData
  infer_instance

private def mixedThirtyTwoSwapData (j : Fin 15) (p : ElementarySwapPosition (Fin 5)) (b : N) : Prop :=
  if activeIn j p.val.1 then
    if activeIn j p.val.2 then True else activePassiveSwap j p.val.1 b
  else
    b ^ 2 = 1 ∧ ∀ k : Fin 5, activeIn j k → mixedThirtyTwoMap (mixedThirtyTwoChartIndex j k) b = b

private instance (j : Fin 15) (p : ElementarySwapPosition (Fin 5)) (b : N) :
    Decidable (mixedThirtyTwoSwapData j p b) := by
  unfold mixedThirtyTwoSwapData
  infer_instance

private def mixedThirtyTwoChartBudget (j : Fin 15) : ℕ :=
  (∏ i : Fin 5, Fintype.card {a : N // mixedThirtyTwoSquareData j i a}) *
    (∏ p : ElementarySwapPosition (Fin 5), Fintype.card {b : N // mixedThirtyTwoSwapData j p b})

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem mixedThirtyTwoChartBudget_sum_le :
    (∑ j : Fin 15, mixedThirtyTwoChartBudget j) ≤ 80857054314496 := by
  decide +kernel

private def RankFiveMixedThirtyTwoChart (j : Fin 15) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N P Q) (x : Fin 5 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧
      ∀ i, S.conjAct (x i) = mixedThirtyTwoAut (mixedThirtyTwoChartIndex j i)

private theorem mixedThirtyTwo_lift_square {P : Type} [Group P]
    (S : GroupExtension N P Q) (x : P) : ∃ a : N, x ^ 2 = S.inl a := by
  have hx : x ^ 2 ∈ S.rightHom.ker :=
    MonoidHom.mem_ker.mpr ((map_pow _ _ _).trans (rankFiveMixedBinaryQuotient_square (S.rightHom x)))
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hx)
  exact ⟨a, ha.symm⟩

private theorem mixedThirtyTwo_lift_swap {P : Type} [Group P]
    (S : GroupExtension N P Q) (x y : P) : ∃ b : N, y * x = S.inl b * (x * y) := by
  have hb : y * x * (x * y)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (y * x * (x * y)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom y) (S.rightHom x), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hb)
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

private theorem rank_five_mixed_thirty_two_chart_normalized (j : Fin 15) (P : FiniteGrp.{0})
    (h : RankFiveMixedThirtyTwoChart j P) :
    ∃ (S : GroupExtension N P Q) (y : Fin 5 → P),
      Function.Bijective (elementaryExtensionWord S y) ∧
      (∀ i, S.conjAct (y i) = mixedThirtyTwoAut (mixedThirtyTwoChartIndex j i)) ∧
      (∀ i, ∃ a : {a : N // mixedThirtyTwoSquareData j i a}, y i ^ 2 = S.inl a.val) ∧
      (∀ p : ElementarySwapPosition (Fin 5), ∃ b : {b : N // mixedThirtyTwoSwapData j p b},
        y p.val.2 * y p.val.1 = S.inl b.val * (y p.val.1 * y p.val.2)) := by
  classical
  obtain ⟨S, x, hbij, hx⟩ := h
  have hzero : activeIn j 0 := mixedSixteenChartRank_pos j
  choose b₀ hb₀ using fun i => mixedThirtyTwo_lift_swap S (x 0) (x i)
  choose c hc using fun i => mixedThirtyTwo_first_swap_normalization j (b₀ i)
  let y (i : Fin 5) := if activeIn j i then x i else S.inl (c i) * x i
  have hqy (i : Fin 5) : S.rightHom (y i) = S.rightHom (x i) := by
    by_cases hi : activeIn j i <;> simp [y, hi, S.rightHom_inl]
  have hy (i : Fin 5) : S.conjAct (y i) = mixedThirtyTwoAut (mixedThirtyTwoChartIndex j i) := by
    calc
      S.conjAct (y i) = S.conjAct (x i) := by
        simp only [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hqy]
      _ = _ := hx i
  have hp (i : Fin 5) (hi : ¬ activeIn j i) : S.conjAct (y i) = 1 := by
    rw [hy, mixedThirtyTwoChartIndex, mixedSixteenChartRow_passive j i (Nat.le_of_not_gt hi)]
    exact mixedThirtyTwoAut_zero
  choose a ha using fun i => mixedThirtyTwo_lift_square S (y i)
  choose b hb using fun (k i : Fin 5) => mixedThirtyTwo_lift_swap S (y k) (y i)
  have hactive (k i : Fin 5) (hi : ¬ activeIn j i) : activePassiveSwap j k (b k i) := by
    refine ⟨activeSwap_mem_norm_ker S (y k) (y i) _ (hy k) (hp i hi) (a k) (b k i)
      (ha k) (hb k i), ?_⟩
    rintro rfl
    have hswap := change_activeSwap S (x 0) (x i) _ (hx 0) (b₀ i) (c i) (hb₀ i)
    have he : b 0 i = c i * (mixedThirtyTwoMap (mixedThirtyTwoChartIndex j 0) (c i))⁻¹ * b₀ i := by
      apply S.inl_injective
      apply mul_right_cancel (b := x 0 * (S.inl (c i) * x i))
      have hh := hb 0 i
      simp only [y, ite_eq_left hzero, ite_eq_right hi] at hh
      exact hh.symm.trans hswap
    rw [he]
    exact hc i
  refine ⟨S, y, elementaryExtensionWord_bijective_congr S x y hqy hbij, hy, fun i => ?_, fun p => ?_⟩
  · refine ⟨⟨a i, fun _ => ?_⟩, ha i⟩
    have hf := fixed_square_of_active_lift S (y i) (a i) (ha i)
    rwa [hy] at hf
  · have hswdata : mixedThirtyTwoSwapData j p (b p.val.1 p.val.2) := by
      unfold mixedThirtyTwoSwapData
      by_cases hi : activeIn j p.val.1
      · rw [ite_eq_left hi]
        by_cases hj : activeIn j p.val.2
        · exact ite_eq_left hj ▸ True.intro
        · rw [ite_eq_right hj]
          exact hactive p.val.1 p.val.2 hj
      · rw [ite_eq_right hi]
        have hj : ¬ activeIn j p.val.2 := fun hj => hi (lt_trans p.property hj)
        have hnorm := activeSwap_mem_norm_ker S (y p.val.1) (y p.val.2) 1
          (hp _ hi) (hp _ hj) (a p.val.1) (b p.val.1 p.val.2) (ha p.val.1) (hb p.val.1 p.val.2)
        change b p.val.1 p.val.2 * (1 : MulAut N) (b p.val.1 p.val.2) = 1 at hnorm
        refine ⟨by simpa only [pow_two, MulAut.one_apply] using hnorm, fun k _ => ?_⟩
        have hf := fixed_swap_of_passive_lifts S (y k) (y p.val.1) (y p.val.2)
          (hp _ hi) (hp _ hj) _ (hb p.val.1 p.val.2)
        rwa [hy] at hf
    exact ⟨⟨b p.val.1 p.val.2, hswdata⟩, hb p.val.1 p.val.2⟩

private theorem rank_five_mixed_thirty_two_chart_classes_le (j : Fin 15) :
    gWith (RankFiveMixedThirtyTwoChart j) 1024 ≤ mixedThirtyTwoChartBudget j := by
  have h := gWith_elementary_extension_chart_le (RankFiveMixedThirtyTwoChart j) 1024
    (fun i => mixedThirtyTwoAut (mixedThirtyTwoChartIndex j i))
    (fun i => {a : N | mixedThirtyTwoSquareData j i a})
    (fun p => {b : N | mixedThirtyTwoSwapData j p b})
    (fun P _ hP => rank_five_mixed_thirty_two_chart_normalized j P hP)
  refine h.trans_eq ?_
  unfold mixedThirtyTwoChartBudget
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr (by ext i; simp)
    intro i hi
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun a => ⟨a.val, a.property⟩
        invFun := fun a => ⟨a.val, a.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · apply Finset.prod_congr (by ext p; simp)
    intro p hp
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun b => ⟨b.val, b.property⟩
        invFun := fun b => ⟨b.val, b.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }

/-- Rank five with a noncentral cyclic sixteen times cyclic two Frattini subgroup. -/
def RankFiveMixedThirtyTwoNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ Nonempty ((frattini P) ≃* N) ∧ ¬ frattini P ≤ Subgroup.center P

/-- The mixed abelian Frattini kernel contributes at most the sum of the
fifteen normalized marked chart budgets. -/
theorem order1024_rank_five_mixed_thirty_two_noncentral_frattini_le :
    gWith RankFiveMixedThirtyTwoNoncentralFrattini 1024 ≤ 80857054314496 := by
  have hcover : ∀ P : FiniteGrp.{0}, Nat.card P = 1024 →
      RankFiveMixedThirtyTwoNoncentralFrattini P → ∃ j, RankFiveMixedThirtyTwoChart j P := by
    rintro P hP ⟨hr, hK, hn⟩
    exact rank_five_mixed_thirty_two_action_chart_cover P hP hr hK hn
  exact ((Higman.gWith_le_sum_of_order_cover _ hcover).trans
    (Finset.sum_le_sum fun j _ => rank_five_mixed_thirty_two_chart_classes_le j)).trans
    mixedThirtyTwoChartBudget_sum_le

end Erdos1160

/-- info: 'Erdos1160.order1024_rank_five_mixed_thirty_two_noncentral_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_five_mixed_thirty_two_noncentral_frattini_le
