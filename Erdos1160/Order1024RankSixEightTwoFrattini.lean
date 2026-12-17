module

public import Erdos1160.RankFiveMixedSixteenActionCharts
import all Erdos1160.RankFiveMixedSixteenActionCharts
import all Erdos1160.RankFiveMixedSixteenActionRange
import all Erdos1160.RankFiveMixedSixteenChartData
import all Erdos1160.NormalizedElementaryActiveExtension
import all Erdos1160.CoupledActiveExtension
import Erdos1160.BinaryActionFour
import Erdos1160.FrattiniQuotientStructure
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Rank-six groups with noncentral cyclic eight times cyclic two Frattini subgroup

The fifteen action rows for the mixed abelian kernel also cover the binary
quotient of rank six. Swaps between two passive lifts have order dividing
two in addition to being fixed by the action.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup Finset

namespace Erdos1160

local notation "N" => MixedAbelianKernelSixteen
local notation "Q" => RankSixBinaryQuotient

local instance rankSixMixedSixteenFintype : Fintype N :=
  inferInstanceAs (Fintype (ZMod 8 × ZMod 2))
local instance rankSixMixedSixteenDecidableEq : DecidableEq N :=
  inferInstanceAs (DecidableEq (ZMod 8 × ZMod 2))

private def rankSixMixedSixteenChartRow (j : Fin 15) (i : Fin 6) : Fin 16 :=
  if h : i.val < 5 then mixedSixteenChartRow j ⟨i.val, h⟩ else 0

private theorem rankSixMixedSixteenChartRow_zero (j : Fin 15) :
    rankSixMixedSixteenChartRow j 0 = mixedSixteenChartRow j 0 := rfl

private theorem rankSixMixedSixteenChartRow_even : ∀ (j : Fin 15) (i : Fin 6),
    (rankSixMixedSixteenChartRow j i).val % 2 = 0 := by
  decide +kernel

private theorem rankSixMixedSixteenChartRow_passive : ∀ (j : Fin 15) (i : Fin 6),
    mixedSixteenChartRank j ≤ i.val → rankSixMixedSixteenChartRow j i = 0 := by
  decide +kernel

private theorem exists_rankSixMixedSixteen_square {P : Type*} [Group P]
    (S : GroupExtension N P Q) (x : P) : ∃ a : N, x ^ 2 = S.inl a := by
  have hx : x ^ 2 ∈ S.rightHom.ker :=
    MonoidHom.mem_ker.mpr ((map_pow _ _ _).trans (rankSixBinaryQuotient_square (S.rightHom x)))
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hx)
  exact ⟨a, ha.symm⟩

private theorem exists_rankSixMixedSixteen_swap {P : Type*} [Group P]
    (S : GroupExtension N P Q) (x y : P) : ∃ b : N, y * x = S.inl b * (x * y) := by
  have hb : y * x * (x * y)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (y * x * (x * y)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom y) (S.rightHom x), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hb)
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

private theorem rankSixMixedSixteen_translate_rightHom {P : Type*} [Group P]
    (S : GroupExtension N P Q) (c : N) (x : P) :
    S.rightHom (S.inl c * x) = S.rightHom x := by
  rw [map_mul, S.rightHom_inl, one_mul]

private theorem rankSixMixedSixteen_translate_action {P : Type*} [Group P]
    (S : GroupExtension N P Q) (c : N) (x : P) :
    S.conjAct (S.inl c * x) = S.conjAct x := by
  simp only [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply]
  rw [rankSixMixedSixteen_translate_rightHom]

private theorem rankSixMixedSixteen_translate_square {P : Type*} [Group P]
    (S : GroupExtension N P Q) (x : P) (c a : N) (ha : x ^ 2 = S.inl a) :
    (S.inl c * x) ^ 2 = S.inl (c * S.conjAct x c * a) := by
  have hx : x * S.inl c = S.inl (S.conjAct x c) * x := by
    rw [S.inl_conjAct_comm]
    group
  calc
    (S.inl c * x) ^ 2 = S.inl c * (x * S.inl c) * x := by rw [pow_two]; group
    _ = S.inl (c * S.conjAct x c) * x ^ 2 := by rw [hx, map_mul, pow_two]; group
    _ = S.inl (c * S.conjAct x c * a) := by simp only [ha, map_mul]

private theorem rankSixMixedSixteen_no_odd_to_second {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (S : GroupExtension MixedAbelianKernelSixteen P RankSixBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) (x : P) (j : Fin 16) (hj : j.val % 2 = 1) :
    S.conjAct x ≠ mixedSixteenAut j := by
  intro hx
  let K := mixedSixteenParity.ker.map S.inl
  let : K.Normal := ⟨fun _ hz y => by
    obtain ⟨b, hb, rfl⟩ := hz
    obtain ⟨i, hi⟩ := mixedSixteenAut_surjective (S.conjAct y)
    rw [← S.inl_conjAct_comm]
    apply Subgroup.mem_map_of_mem
    change mixedSixteenParity b = 1 at hb
    change mixedSixteenParity (S.conjAct y b) = 1
    rw [← hi]
    exact (mixedSixteenParity_mul_unit i b).trans hb⟩
  have hsquare (y : P) : y ^ 2 ∈ K := by
    obtain ⟨a, ha⟩ := exists_rankSixMixedSixteen_square S y
    rw [ha]
    apply Subgroup.mem_map_of_mem
    rw [MonoidHom.mem_ker]
    by_cases ht : S.conjAct y = 1
    · obtain ⟨b, hb⟩ := exists_rankSixMixedSixteen_swap S x y
      have hpair := activePairRelation_of_lifts S x y _ hx ht a b ha hb
      exact mixedSixteen_active_pair_even j a b hj hpair
    · obtain ⟨i, hi⟩ := mixedSixteenAut_surjective (S.conjAct y)
      have hi₀ : i ≠ 0 := fun h => ht (hi.symm.trans (h.symm ▸ mixedSixteenAut_zero))
      have h2 : (S.conjAct y) ^ 2 = 1 := by
        rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply,
          ← map_pow, rankSixBinaryQuotient_square, map_one]
      have h2' (z : MixedAbelianKernelSixteen) : mixedSixteenMap i (mixedSixteenMap i z) = z :=
        congrArg (fun e : MulAut MixedAbelianKernelSixteen => e z) (hi ▸ h2)
      have hcomm : Commute (S.conjAct y) (S.conjAct x) := by
        simp only [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply]
        exact (Commute.all _ _).map S.quotientActionOfCommKernel
      rw [← hi, hx] at hcomm
      have hc' (z : MixedAbelianKernelSixteen) :
          mixedSixteenMap i (mixedSixteenMap j z) = mixedSixteenMap j (mixedSixteenMap i z) :=
        congrArg (fun e : MulAut MixedAbelianKernelSixteen => e z) hcomm.eq
      have hfix := fixed_square_of_active_lift S y a ha
      rw [← hi] at hfix
      exact mixedSixteen_fixed_by_commuting_involution_even j i a hj hi₀ h2' hc' hfix
  let q := QuotientGroup.mk' K
  have hq (z : P ⧸ K) : z ^ 2 = 1 := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K z
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (y ^ 2)).mpr (hsquare y)
  have hinv (z : P ⧸ K) : z⁻¹ = z :=
    inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hq z)
  have hcomm (y z : P) : q y * q z = q z * q y := by
    calc
      q y * q z = (q y * q z)⁻¹ := (hinv _).symm
      _ = (q z)⁻¹ * (q y)⁻¹ := mul_inv_rev _ _
      _ = q z * q y := by rw [hinv, hinv]
  have hFrattini := exponentTwoLayer_top_le_ker q hcomm (fun y => hq (q y))
  rw [exponentTwoLayer_top_eq_frattini hp, show q.ker = K from QuotientGroup.ker_mk' K] at hFrattini
  let a : MixedAbelianKernelSixteen := Multiplicative.ofAdd (1, 0)
  have haΦ : S.inl a ∈ frattini P :=
    hS ▸ S.range_inl_eq_ker_rightHom ▸ ⟨a, rfl⟩
  obtain ⟨b, hb, hba⟩ := hFrattini haΦ
  have he : b = a := S.inl_injective hba
  exact (by decide +kernel : mixedSixteenParity a ≠ 1) (he ▸ MonoidHom.mem_ker.mp hb)

private theorem mixed_sixteen_frattini_rank_six_action_indices {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (S : GroupExtension MixedAbelianKernelSixteen P RankSixBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) (x : P) :
    ∃ i : Fin 16, i.val % 2 = 0 ∧ S.conjAct x = mixedSixteenAut i := by
  obtain ⟨i, hi⟩ := mixedSixteenAut_surjective (S.conjAct x)
  have hex : ¬ (i.val % 2 = 1) := fun hj =>
    rankSixMixedSixteen_no_odd_to_second hp S hS x i hj hi.symm
  exact ⟨i, by omega, hi.symm⟩

private abbrev rankSixActiveIn (j : Fin 15) (i : Fin 6) : Prop := i.val < mixedSixteenChartRank j

private def rankSixActivePassiveSwap (j : Fin 15) (i : Fin 6) (b : N) : Prop :=
  b * mixedSixteenMap (rankSixMixedSixteenChartRow j i) b = 1 ∧
    (i = 0 → b.toAdd.1.val < swapCoordinateLimit (rankSixMixedSixteenChartRow j i))

private instance (j : Fin 15) (i : Fin 6) (b : N) :
    Decidable (rankSixActivePassiveSwap j i b) := by
  unfold rankSixActivePassiveSwap
  infer_instance

private def rankSixMixedSixteenSquareData (j : Fin 15) (i : Fin 6) (a : N) : Prop :=
  if rankSixActiveIn j i then
    mixedSixteenMap (rankSixMixedSixteenChartRow j i) a = a ∧
      a.toAdd.1.val < squareCoordinateLimit (rankSixMixedSixteenChartRow j i)
  else
    ∀ k : Fin 6, rankSixActiveIn j k → ∃ b : N, rankSixActivePassiveSwap j k b ∧
      mixedSixteenMap (rankSixMixedSixteenChartRow j k) a * a⁻¹ * b ^ 2 = 1

private instance (j : Fin 15) (i : Fin 6) (a : N) :
    Decidable (rankSixMixedSixteenSquareData j i a) := by
  unfold rankSixMixedSixteenSquareData
  infer_instance

private def rankSixMixedSixteenSwapData (j : Fin 15) (p : ElementarySwapPosition (Fin 6)) (b : N) :
    Prop :=
  if rankSixActiveIn j p.val.1 then
    if rankSixActiveIn j p.val.2 then True else rankSixActivePassiveSwap j p.val.1 b
  else
    b ^ 2 = 1 ∧ ∀ k : Fin 6, rankSixActiveIn j k →
      mixedSixteenMap (rankSixMixedSixteenChartRow j k) b = b

private instance (j : Fin 15) (p : ElementarySwapPosition (Fin 6)) (b : N) :
    Decidable (rankSixMixedSixteenSwapData j p b) := by
  unfold rankSixMixedSixteenSwapData
  infer_instance

/-- Number of candidate records in each normalized chart. -/
private def rankSixMixedSixteenChartBudget (j : Fin 15) : ℕ :=
  (∏ i : Fin 6, Fintype.card {a : N // rankSixMixedSixteenSquareData j i a}) *
    (∏ p : ElementarySwapPosition (Fin 6), Fintype.card {b : N // rankSixMixedSixteenSwapData j p b})

private def RankSixMixedSixteenChart (j : Fin 15) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension MixedAbelianKernelSixteen P RankSixBinaryQuotient) (x : Fin 6 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧
      ∀ i, S.conjAct (x i) = mixedSixteenAut (rankSixMixedSixteenChartRow j i)

private theorem rank_six_mixed_sixteen_chart_normalized (j : Fin 15) (P : FiniteGrp.{0})
    (h : RankSixMixedSixteenChart j P) :
    ∃ (S : GroupExtension N P Q) (y : Fin 6 → P),
      Function.Bijective (elementaryExtensionWord S y) ∧
      (∀ i, S.conjAct (y i) = mixedSixteenAut (rankSixMixedSixteenChartRow j i)) ∧
      (∀ i, ∃ a : {a : N // rankSixMixedSixteenSquareData j i a}, y i ^ 2 = S.inl a.val) ∧
      (∀ p : ElementarySwapPosition (Fin 6), ∃ b : {b : N // rankSixMixedSixteenSwapData j p b},
        y p.val.2 * y p.val.1 = S.inl b.val * (y p.val.1 * y p.val.2)) := by
  classical
  obtain ⟨S, x, hbij, hx⟩ := h
  choose a ha using fun i => exists_rankSixMixedSixteen_square S (x i)
  choose c hc using fun i =>
    mixedSixteen_square_normalization (rankSixMixedSixteenChartRow j i) (a i)
      (rankSixMixedSixteenChartRow_even j i)
  let x' (i : Fin 6) := if rankSixActiveIn j i then S.inl (c i) * x i else x i
  have hx' (i : Fin 6) : S.conjAct (x' i) = mixedSixteenAut (rankSixMixedSixteenChartRow j i) := by
    by_cases hi : rankSixActiveIn j i
    · simpa only [x', ite_eq_left hi, rankSixMixedSixteen_translate_action] using hx i
    · simpa only [x', ite_eq_right hi] using hx i
  have hqx' (i : Fin 6) : S.rightHom (x' i) = S.rightHom (x i) := by
    by_cases hi : rankSixActiveIn j i
    · simp only [x', ite_eq_left hi, rankSixMixedSixteen_translate_rightHom]
    · simp only [x', ite_eq_right hi]
  have hzero : rankSixActiveIn j 0 := mixedSixteenChartRank_pos j
  choose b₀ hb₀ using fun i => exists_rankSixMixedSixteen_swap S (x' 0) (x' i)
  choose d hd using fun i => mixedSixteen_swap_normalization j (b₀ i)
  let y (i : Fin 6) := if rankSixActiveIn j i then x' i else S.inl (d i) * x' i
  have hy (i : Fin 6) : S.conjAct (y i) = mixedSixteenAut (rankSixMixedSixteenChartRow j i) := by
    by_cases hi : rankSixActiveIn j i
    · simpa only [y, ite_eq_left hi] using hx' i
    · simpa only [y, ite_eq_right hi, rankSixMixedSixteen_translate_action] using hx' i
  have hqy (i : Fin 6) : S.rightHom (y i) = S.rightHom (x i) := by
    by_cases hi : rankSixActiveIn j i
    · simpa only [y, ite_eq_left hi] using hqx' i
    · simpa only [y, ite_eq_right hi, rankSixMixedSixteen_translate_rightHom] using hqx' i
  have hp (i : Fin 6) (hi : ¬ rankSixActiveIn j i) : S.conjAct (y i) = 1 := by
    rw [hy, rankSixMixedSixteenChartRow_passive j i (Nat.le_of_not_gt hi), mixedSixteenAut_zero]
  choose asq hasq using fun i => exists_rankSixMixedSixteen_square S (y i)
  choose b hb using fun (k i : Fin 6) => exists_rankSixMixedSixteen_swap S (y k) (y i)
  have hactive (k i : Fin 6) (hi : ¬ rankSixActiveIn j i) : rankSixActivePassiveSwap j k (b k i) := by
    refine ⟨activeSwap_mem_norm_ker S (y k) (y i) _ (hy k) (hp i hi) (asq k) (b k i)
      (hasq k) (hb k i), ?_⟩
    rintro rfl
    have hswap := change_activeSwap S (x' 0) (x' i) _ (hx' 0) (b₀ i) (d i) (hb₀ i)
    have hh : b 0 i = d i * (mixedSixteenMap (rankSixMixedSixteenChartRow j 0) (d i))⁻¹ * b₀ i := by
      apply S.inl_injective
      apply mul_right_cancel (b := x' 0 * (S.inl (d i) * x' i))
      have hh := hb 0 i
      simp only [y, ite_eq_left hzero, ite_eq_right hi] at hh
      exact hh.symm.trans hswap
    rw [hh]
    simpa only [rankSixMixedSixteenChartRow_zero] using hd i
  refine ⟨S, y, elementaryExtensionWord_bijective_congr S x y hqy hbij, hy, fun i => ?_, fun p => ?_⟩
  · have hsqdata : rankSixMixedSixteenSquareData j i (asq i) := by
      unfold rankSixMixedSixteenSquareData
      by_cases hi : rankSixActiveIn j i
      · rw [ite_eq_left hi]
        have hf := fixed_square_of_active_lift S (y i) (asq i) (hasq i)
        rw [hy] at hf
        refine ⟨hf, ?_⟩
        have hs := rankSixMixedSixteen_translate_square S (x i) (c i) (a i) (ha i)
        rw [hx] at hs
        change (S.inl (c i) * x i) ^ 2 =
          S.inl (c i * mixedSixteenMap (rankSixMixedSixteenChartRow j i) (c i) * a i) at hs
        have hnorm : asq i = c i * mixedSixteenMap (rankSixMixedSixteenChartRow j i) (c i) * a i :=
          S.inl_injective ((hasq i).symm.trans (by simpa only [y, x', ite_eq_left hi] using hs))
        rw [hnorm]
        exact hc i
      · rw [ite_eq_right hi]
        intro k hk
        exact ⟨b k i, hactive k i hi,
          activePairRelation_of_lifts S (y k) (y i) _ (hy k) (hp i hi) (asq i) (b k i)
            (hasq i) (hb k i)⟩
    exact ⟨⟨asq i, hsqdata⟩, hasq i⟩
  · have hswdata : rankSixMixedSixteenSwapData j p (b p.val.1 p.val.2) := by
      unfold rankSixMixedSixteenSwapData
      by_cases hi : rankSixActiveIn j p.val.1
      · rw [ite_eq_left hi]
        by_cases hj : rankSixActiveIn j p.val.2
        · exact ite_eq_left hj ▸ True.intro
        · rw [ite_eq_right hj]
          exact hactive p.val.1 p.val.2 hj
      · rw [ite_eq_right hi]
        have hj : ¬ rankSixActiveIn j p.val.2 := fun hj => hi (lt_trans p.property hj)
        have hnorm := activeSwap_mem_norm_ker S (y p.val.1) (y p.val.2) 1
          (hp _ hi) (hp _ hj) (asq p.val.1) (b p.val.1 p.val.2)
          (hasq p.val.1) (hb p.val.1 p.val.2)
        change b p.val.1 p.val.2 * (1 : MulAut N) (b p.val.1 p.val.2) = 1 at hnorm
        refine ⟨by simpa only [pow_two, MulAut.one_apply] using hnorm, fun k _ => ?_⟩
        have hf := fixed_swap_of_passive_lifts S (y k) (y p.val.1) (y p.val.2)
          (hp _ hi) (hp _ hj) _ (hb p.val.1 p.val.2)
        rwa [hy] at hf
    exact ⟨⟨b p.val.1 p.val.2, hswdata⟩, hb p.val.1 p.val.2⟩

private theorem rank_six_mixed_sixteen_chart_classes_le (j : Fin 15) :
    gWith (RankSixMixedSixteenChart j) 1024 ≤ rankSixMixedSixteenChartBudget j := by
  have h := gWith_elementary_extension_chart_le (RankSixMixedSixteenChart j) 1024
    (fun i => mixedSixteenAut (rankSixMixedSixteenChartRow j i))
    (fun i => {a : N | rankSixMixedSixteenSquareData j i a})
    (fun p => {b : N | rankSixMixedSixteenSwapData j p b})
    (fun P _ hP => rank_six_mixed_sixteen_chart_normalized j P hP)
  refine h.trans_eq ?_
  unfold rankSixMixedSixteenChartBudget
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

private abbrev rankSixMixedSixteenBasisVector (i : Fin 6) : RankSixBinaryQuotient :=
  Multiplicative.ofAdd (Pi.single i 1)

private theorem mixedSixteenChartRank_le_six : ∀ j : Fin 15, mixedSixteenChartRank j ≤ 6 := by
  decide +kernel

private theorem rankSixMixedSixteenRow_basis (j : Fin 15) (hDim : mixedSixteenChartRank j ≤ 6)
    (i : Fin 6) :
    mixedSixteenEvenIndex (mixedSixteenRowValue j (Multiplicative.ofAdd
      (fun k : Fin (mixedSixteenChartRank j) => (Pi.single i (1 : ZMod 2) : Fin 6 → ZMod 2)
        (Fin.castLE hDim k)))) = rankSixMixedSixteenChartRow j i := by
  exact (by decide +kernel : ∀ (r : Fin 15) (a : Fin 6),
    mixedSixteenEvenIndex (mixedSixteenRowValue r (Multiplicative.ofAdd
      (fun k : Fin (mixedSixteenChartRank r) => (Pi.single a (1 : ZMod 2) : Fin 6 → ZMod 2)
        (Fin.castLE (mixedSixteenChartRank_le_six r) k)))) = rankSixMixedSixteenChartRow r a) j i

private theorem rankSixMixedSixteenExtension_range_rep {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P)
    (S : GroupExtension MixedAbelianKernelSixteen P RankSixBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) :
    ∀ a ∈ S.quotientActionOfCommKernel.range, ∃ i : Fin 8, mixedSixteenEvenAut i = a := by
  rintro _ ⟨q, rfl⟩
  obtain ⟨x, hx⟩ := S.rightHom_surjective q
  obtain ⟨i, hi, hact⟩ := mixed_sixteen_frattini_rank_six_action_indices hp S hS x
  rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx] at hact
  let i' : Fin 8 := ⟨i.val / 2, by omega⟩
  have hindex : mixedSixteenEvenIndex i' = i := Fin.ext (by
    change 2 * (i.val / 2) = i.val
    omega)
  exact ⟨i', (congrArg mixedSixteenAut hindex).trans hact.symm⟩

private theorem rankSixMixedSixteenExtension_range_nontrivial {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P)
    (S : GroupExtension MixedAbelianKernelSixteen P RankSixBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) (hn : ¬ frattini P ≤ center P) :
    ∃ i : Fin 8, i ≠ 0 ∧ mixedSixteenEvenAut i ∈ S.quotientActionOfCommKernel.range := by
  classical
  by_contra! h
  apply hn
  intro a ha
  have ha' : a ∈ S.inl.range := (S.range_inl_eq_ker_rightHom.trans hS).symm ▸ ha
  obtain ⟨z, rfl⟩ := MonoidHom.mem_range.mp ha'
  apply mem_center_iff.mpr
  intro g
  have hrange : S.conjAct g ∈ S.quotientActionOfCommKernel.range := by
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply]
    exact ⟨_, rfl⟩
  obtain ⟨i, hi⟩ := rankSixMixedSixteenExtension_range_rep hp S hS _ hrange
  have hi' : i = 0 := by
    by_contra hne
    exact h i hne (hi.symm ▸ hrange)
  have hact : S.conjAct g = 1 := by
    rw [← hi, hi', mixedSixteenEvenAut_zero]
  have hz := S.inl_conjAct_comm (e := g) (n := z)
  rw [hact, MulAut.one_apply] at hz
  exact (eq_mul_inv_iff_mul_eq.mp hz).symm

private theorem rankSixMixedSixteenExtension_chart_coordinates {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P)
    (S : GroupExtension MixedAbelianKernelSixteen P RankSixBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) (hn : ¬ frattini P ≤ center P) :
    ∃ (j : Fin 15) (w : RankSixBinaryQuotient ≃* RankSixBinaryQuotient),
      ∀ i, S.quotientActionOfCommKernel (w (rankSixMixedSixteenBasisVector i)) =
        mixedSixteenAut (rankSixMixedSixteenChartRow j i) := by
  classical
  let φ := S.quotientActionOfCommKernel
  let b (i : Fin 8) : Bool := decide (mixedSixteenEvenAut i ∈ φ.range)
  have hb0 : b 0 = true := by
    apply decide_eq_true
    rw [mixedSixteenEvenAut_zero]
    exact φ.range.one_mem
  have hb1 : ∃ i, i ≠ 0 ∧ b i = true := by
    obtain ⟨i, hi, hφ⟩ := rankSixMixedSixteenExtension_range_nontrivial hp S hS hn
    exact ⟨i, hi, decide_eq_true hφ⟩
  have hbmul (i j : Fin 8) (hi : b i = true) (hj : b j = true) : b (i ^^^ j) = true := by
    apply decide_eq_true
    rw [mixedSixteenEvenAut_mul]
    exact φ.range.mul_mem (of_decide_eq_true hi) (of_decide_eq_true hj)
  obtain ⟨j, hj⟩ := mixedSixteenImageTable_cover b hb0 hb1 hbmul
  have hEq : φ.range = (mixedSixteenRowHom j).range := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, hi⟩ := rankSixMixedSixteenExtension_range_rep hp S hS a ha
      obtain ⟨v, hv⟩ := (hj i).mp (decide_eq_true (hi.symm ▸ ha))
      exact ⟨v, (congrArg mixedSixteenEvenAut hv).trans hi⟩
    · rintro ⟨v, rfl⟩
      exact of_decide_eq_true ((hj _).mpr ⟨v, rfl⟩)
  let e := MonoidHom.ofInjective (mixedSixteenRowHom_injective j)
  let k : φ.range ≃* RowDomain j := (MulEquiv.subgroupCongr hEq).trans e.symm
  obtain ⟨hDim, w, hw⟩ := exists_binary_action_coordinates φ k
  refine ⟨j, w, fun i => ?_⟩
  let q := φ.rangeRestrict (w (rankSixMixedSixteenBasisVector i))
  have hq : k q = Multiplicative.ofAdd
      (fun l : Fin (mixedSixteenChartRank j) => (Pi.single i (1 : ZMod 2) : Fin 6 → ZMod 2)
        (Fin.castLE hDim l)) :=
    Multiplicative.toAdd.injective (funext (hw (Pi.single i 1)))
  have hback : mixedSixteenRowHom j (k q) = q.val := by
    change mixedSixteenRowHom j (e.symm (MulEquiv.subgroupCongr hEq q)) = _
    exact congrArg Subtype.val (e.apply_symm_apply _)
  calc
    _ = mixedSixteenRowHom j (k q) := hback.symm
    _ = mixedSixteenAut (rankSixMixedSixteenChartRow j i) := by
      rw [hq]
      exact congrArg mixedSixteenAut (rankSixMixedSixteenRow_basis j hDim i)

private theorem rank_six_mixed_sixteen_action_chart_cover (P : FiniteGrp.{0})
    (hP : Nat.card P = 1024) (hr : Group.rank P = 6)
    (hK : Nonempty ((frattini P) ≃* MixedAbelianKernelSixteen)) (hn : ¬ frattini P ≤ center P) :
    ∃ (j : Fin 15)
      (S : GroupExtension MixedAbelianKernelSixteen P RankSixBinaryQuotient) (x : Fin 6 → P),
      Function.Bijective (elementaryExtensionWord S x) ∧
        ∀ i, S.conjAct (x i) = mixedSixteenAut (rankSixMixedSixteenChartRow j i) := by
  obtain ⟨u⟩ := hK
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* RankSixBinaryQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 6 → ZMod 2)
    rw [← hr]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hS : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  obtain ⟨j, w, hw⟩ := rankSixMixedSixteenExtension_chart_coordinates hp S hS hn
  choose x hx using fun i : Fin 6 => S.rightHom_surjective (w (rankSixMixedSixteenBasisVector i))
  let T := remarkExtensionQuotient S w.symm
  have hT (i : Fin 6) : T.rightHom (x i) = rankSixMixedSixteenBasisVector i := by
    change w.symm (S.rightHom (x i)) = _
    rw [hx i, w.symm_apply_apply]
  refine ⟨j, T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hT, fun i => ?_⟩
  rw [remarkExtensionQuotient_conjAct, S.conjAct_eq_quotientActionOfCommKernel_comp,
    MonoidHom.comp_apply, hx i]
  exact hw i

/-- The rank-six family with noncentral Frattini isomorphic to cyclic eight
times cyclic two. -/
def RankSixEightTwoNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 6 ∧ Nonempty (frattini P ≃* MixedAbelianKernelSixteen) ∧
    ¬ frattini P ≤ center P

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem rankSixMixedSixteenChartBudget_sum :
    (∑ j : Fin 15, rankSixMixedSixteenChartBudget j) = 144190642061312 := by
  decide +kernel

/-- The full rank-six noncentral cyclic eight times cyclic two Frattini
family is covered by the fifteen normalized charts. -/
theorem order1024_rank_six_eight_two_noncentral_frattini_classes_le :
    gWith RankSixEightTwoNoncentralFrattini 1024 ≤ 144190642061312 := by
  have hcover : ∀ P : FiniteGrp.{0}, Nat.card P = 1024 →
      RankSixEightTwoNoncentralFrattini P → ∃ j : Fin 15, RankSixMixedSixteenChart j P := by
    rintro P hP ⟨hr, hK, hn⟩
    exact rank_six_mixed_sixteen_action_chart_cover P hP hr hK hn
  refine (Higman.gWith_le_sum_of_order_cover RankSixMixedSixteenChart hcover).trans ?_
  exact (Finset.sum_le_sum fun j _ => rank_six_mixed_sixteen_chart_classes_le j).trans_eq
    rankSixMixedSixteenChartBudget_sum

end Erdos1160

/-- info: 'Erdos1160.order1024_rank_six_eight_two_noncentral_frattini_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_six_eight_two_noncentral_frattini_classes_le
