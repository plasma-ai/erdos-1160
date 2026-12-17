module

public import Erdos1160.RankFiveMixedSixteenChartData
import all Erdos1160.RankFiveMixedSixteenChartData
import all Erdos1160.NormalizedElementaryActiveExtension
import all Erdos1160.CoupledActiveExtension
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Normalized charts for rank-five extensions by the mixed abelian kernel
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

local instance mixedSixteenCountFintype : Fintype MixedAbelianKernelSixteen :=
  inferInstanceAs (Fintype (ZMod 8 × ZMod 2))
local instance mixedSixteenCountDecidableEq : DecidableEq MixedAbelianKernelSixteen :=
  inferInstanceAs (DecidableEq (ZMod 8 × ZMod 2))

local notation "N" => MixedAbelianKernelSixteen
local notation "Q" => RankFiveMixedBinaryQuotient

private theorem exists_mixedSixteen_square {P : Type} [Group P]
    (S : GroupExtension N P Q) (x : P) : ∃ a : N, x ^ 2 = S.inl a := by
  have hx : x ^ 2 ∈ S.rightHom.ker :=
    MonoidHom.mem_ker.mpr ((map_pow _ _ _).trans (rankFiveMixedBinaryQuotient_square (S.rightHom x)))
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hx)
  exact ⟨a, ha.symm⟩

private theorem exists_mixedSixteen_swap {P : Type} [Group P]
    (S : GroupExtension N P Q) (x y : P) : ∃ b : N, y * x = S.inl b * (x * y) := by
  have hb : y * x * (x * y)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (y * x * (x * y)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom y) (S.rightHom x), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hb)
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

private theorem mixedSixteen_translate_rightHom {P : Type} [Group P]
    (S : GroupExtension N P Q) (c : N) (x : P) :
    S.rightHom (S.inl c * x) = S.rightHom x := by
  rw [map_mul, S.rightHom_inl, one_mul]

private theorem mixedSixteen_translate_action {P : Type} [Group P]
    (S : GroupExtension N P Q) (c : N) (x : P) :
    S.conjAct (S.inl c * x) = S.conjAct x := by
  simp only [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply]
  rw [mixedSixteen_translate_rightHom]

private theorem mixedSixteen_translate_square {P : Type} [Group P]
    (S : GroupExtension N P Q) (x : P) (c a : N) (ha : x ^ 2 = S.inl a) :
    (S.inl c * x) ^ 2 = S.inl (c * S.conjAct x c * a) := by
  have hx : x * S.inl c = S.inl (S.conjAct x c) * x := by
    rw [S.inl_conjAct_comm]
    group
  calc
    (S.inl c * x) ^ 2 = S.inl c * (x * S.inl c) * x := by rw [pow_two]; group
    _ = S.inl (c * S.conjAct x c) * x ^ 2 := by rw [hx, map_mul, pow_two]; group
    _ = S.inl (c * S.conjAct x c * a) := by simp only [ha, map_mul]

/-- A chart whose lifts induce the actions in one row of the image table. -/
def RankFiveMixedSixteenChart (j : Fin 15) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension MixedAbelianKernelSixteen P RankFiveMixedBinaryQuotient) (x : Fin 5 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧
      ∀ i, S.conjAct (x i) = mixedSixteenAut (mixedSixteenChartRow j i)

private theorem rank_five_mixed_sixteen_chart_normalized (j : Fin 15) (P : FiniteGrp.{0})
    (h : RankFiveMixedSixteenChart j P) :
    ∃ (S : GroupExtension N P Q) (y : Fin 5 → P),
      Function.Bijective (elementaryExtensionWord S y) ∧
      (∀ i, S.conjAct (y i) = mixedSixteenAut (mixedSixteenChartRow j i)) ∧
      (∀ i, ∃ a : {a : N // mixedSixteenSquareData j i a}, y i ^ 2 = S.inl a.val) ∧
      (∀ p : ElementarySwapPosition (Fin 5), ∃ b : {b : N // mixedSixteenSwapData j p b},
        y p.val.2 * y p.val.1 = S.inl b.val * (y p.val.1 * y p.val.2)) := by
  classical
  obtain ⟨S, x, hbij, hx⟩ := h
  choose a ha using fun i => exists_mixedSixteen_square S (x i)
  choose c hc using fun i =>
    mixedSixteen_square_normalization (mixedSixteenChartRow j i) (a i) (mixedSixteenChartRow_even j i)
  let x' (i : Fin 5) := if activeIn j i then S.inl (c i) * x i else x i
  have hx' (i : Fin 5) : S.conjAct (x' i) = mixedSixteenAut (mixedSixteenChartRow j i) := by
    by_cases hi : activeIn j i
    · simpa only [x', ite_eq_left hi, mixedSixteen_translate_action] using hx i
    · simpa only [x', ite_eq_right hi] using hx i
  have hqx' (i : Fin 5) : S.rightHom (x' i) = S.rightHom (x i) := by
    by_cases hi : activeIn j i
    · simp only [x', ite_eq_left hi, mixedSixteen_translate_rightHom]
    · simp only [x', ite_eq_right hi]
  have hzero : activeIn j 0 := mixedSixteenChartRank_pos j
  choose b₀ hb₀ using fun i => exists_mixedSixteen_swap S (x' 0) (x' i)
  choose d hd using fun i => mixedSixteen_swap_normalization j (b₀ i)
  let y (i : Fin 5) := if activeIn j i then x' i else S.inl (d i) * x' i
  have hy (i : Fin 5) : S.conjAct (y i) = mixedSixteenAut (mixedSixteenChartRow j i) := by
    by_cases hi : activeIn j i
    · simpa only [y, ite_eq_left hi] using hx' i
    · simpa only [y, ite_eq_right hi, mixedSixteen_translate_action] using hx' i
  have hqy (i : Fin 5) : S.rightHom (y i) = S.rightHom (x i) := by
    by_cases hi : activeIn j i
    · simpa only [y, ite_eq_left hi] using hqx' i
    · simpa only [y, ite_eq_right hi, mixedSixteen_translate_rightHom] using hqx' i
  have hp (i : Fin 5) (hi : ¬ activeIn j i) : S.conjAct (y i) = 1 := by
    rw [hy, mixedSixteenChartRow_passive j i (Nat.le_of_not_gt hi), mixedSixteenAut_zero]
  choose asq hasq using fun i => exists_mixedSixteen_square S (y i)
  choose b hb using fun (k i : Fin 5) => exists_mixedSixteen_swap S (y k) (y i)
  have hactive (k i : Fin 5) (hi : ¬ activeIn j i) : activePassiveSwap j k (b k i) := by
    refine ⟨activeSwap_mem_norm_ker S (y k) (y i) _ (hy k) (hp i hi) (asq k) (b k i)
      (hasq k) (hb k i), ?_⟩
    rintro rfl
    have hswap := change_activeSwap S (x' 0) (x' i) _ (hx' 0) (b₀ i) (d i) (hb₀ i)
    have hh : b 0 i = d i * (mixedSixteenMap (mixedSixteenChartRow j 0) (d i))⁻¹ * b₀ i := by
      apply S.inl_injective
      apply mul_right_cancel (b := x' 0 * (S.inl (d i) * x' i))
      have hh := hb 0 i
      simp only [y, ite_eq_left hzero, ite_eq_right hi] at hh
      exact hh.symm.trans hswap
    rw [hh]
    exact hd i
  refine ⟨S, y, elementaryExtensionWord_bijective_congr S x y hqy hbij, hy, fun i => ?_, fun p => ?_⟩
  · have hsqdata : mixedSixteenSquareData j i (asq i) := by
      unfold mixedSixteenSquareData
      by_cases hi : activeIn j i
      · rw [ite_eq_left hi]
        have hf := fixed_square_of_active_lift S (y i) (asq i) (hasq i)
        rw [hy] at hf
        refine ⟨hf, ?_⟩
        have hs := mixedSixteen_translate_square S (x i) (c i) (a i) (ha i)
        rw [hx] at hs
        change (S.inl (c i) * x i) ^ 2 =
          S.inl (c i * mixedSixteenMap (mixedSixteenChartRow j i) (c i) * a i) at hs
        have hnorm : asq i = c i * mixedSixteenMap (mixedSixteenChartRow j i) (c i) * a i :=
          S.inl_injective ((hasq i).symm.trans (by simpa only [y, x', ite_eq_left hi] using hs))
        rw [hnorm]
        exact hc i
      · rw [ite_eq_right hi]
        intro k hk
        exact ⟨b k i, hactive k i hi,
          activePairRelation_of_lifts S (y k) (y i) _ (hy k) (hp i hi) (asq i) (b k i)
            (hasq i) (hb k i)⟩
    exact ⟨⟨asq i, hsqdata⟩, hasq i⟩
  · have hswdata : mixedSixteenSwapData j p (b p.val.1 p.val.2) := by
      unfold mixedSixteenSwapData
      by_cases hi : activeIn j p.val.1
      · rw [ite_eq_left hi]
        by_cases hj : activeIn j p.val.2
        · exact ite_eq_left hj ▸ True.intro
        · rw [ite_eq_right hj]
          exact hactive p.val.1 p.val.2 hj
      · rw [ite_eq_right hi]
        have hj : ¬ activeIn j p.val.2 := fun hj => hi (lt_trans p.property hj)
        intro k hk
        have hf := fixed_swap_of_passive_lifts S (y k) (y p.val.1) (y p.val.2)
          (hp _ hi) (hp _ hj) _ (hb p.val.1 p.val.2)
        rwa [hy] at hf
    exact ⟨⟨b p.val.1 p.val.2, hswdata⟩, hb p.val.1 p.val.2⟩

private theorem rank_five_mixed_sixteen_chart_classes_le (j : Fin 15) :
    gWith (RankFiveMixedSixteenChart j) 512 ≤ mixedSixteenChartBudget j := by
  have h := gWith_elementary_extension_chart_le (RankFiveMixedSixteenChart j) 512
    (fun i => mixedSixteenAut (mixedSixteenChartRow j i))
    (fun i => {a : N | mixedSixteenSquareData j i a})
    (fun p => {b : N | mixedSixteenSwapData j p b})
    (fun P _ hP => rank_five_mixed_sixteen_chart_normalized j P hP)
  refine h.trans_eq ?_
  unfold mixedSixteenChartBudget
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

/-- Fifteen normalized charts bound all groups in any family they cover. -/
theorem rank_five_mixed_sixteen_classes_le_of_chart_cover (P : FiniteGrp.{0} → Prop)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = 512 → P E →
      ∃ j : Fin 15, RankFiveMixedSixteenChart j E) :
    gWith P 512 ≤ 2 ^ 41 := by
  refine (Higman.gWith_le_sum_of_order_cover RankFiveMixedSixteenChart hP).trans ?_
  exact (Finset.sum_le_sum fun j _ => rank_five_mixed_sixteen_chart_classes_le j).trans
    mixedSixteenChartBudget_sum_le

end Erdos1160

/-- info: 'Erdos1160.rank_five_mixed_sixteen_classes_le_of_chart_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_five_mixed_sixteen_classes_le_of_chart_cover
