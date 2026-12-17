module

public import Erdos1160.RankFiveFourTwoTwoTrivialProjection
import all Erdos1160.RankFiveFourTwoTwoTrivialProjection
import all Erdos1160.RankFiveFourTwoTwoTopRows
import all Erdos1160.RankFiveMixedSixteenTopCharts
import all Erdos1160.NormalizedElementaryActiveExtension
import Erdos1160.AbelianExtensionTripleSwap
import Erdos1160.BinaryActionFour
import Erdos1160.ElementaryBinaryWordChart
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.SingleActiveExtension

/-!
# Rank-six mixed abelian Frattini charts with trivial plane action

The rank-five markings use at most three active coordinates. The same
finite table therefore marks the rank-six actions, with an extra passive
coordinate. Squares and swaps give the rank-six chart budgets.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset Subgroup

namespace Erdos1160

local notation "N₁₆" => InversionMixedKernelSixteen
local notation "Q₆" => RankSixBinaryQuotient

local instance topChartKernelFintype : Fintype N₁₆ :=
  inferInstanceAs (Fintype (ZMod 4 × (Fin 2 → ZMod 2)))
local instance topChartKernelDecidableEq : DecidableEq N₁₆ :=
  inferInstanceAs (DecidableEq (ZMod 4 × (Fin 2 → ZMod 2)))

private def rankSixTopMarkingRow (j : Fin 5) (i : Fin 6) : Fin 8 :=
  if hi : i.val < 5 then topMarkingRow j ⟨i.val, hi⟩ else 0

private theorem topMarkingRank_le_six (j : Fin 5) : topMarkingRank j ≤ 6 :=
  (topMarkingRank_le_five j).trans (by decide)

private theorem rankSixTopMarkingRow_basis (j : Fin 5) (hDim : topMarkingRank j ≤ 6) (i : Fin 6) :
    topMarkingRowValue j (Multiplicative.ofAdd (fun k : Fin (topMarkingRank j) =>
      (Pi.single i (1 : ZMod 2) : Fin 6 → ZMod 2) (Fin.castLE hDim k))) = rankSixTopMarkingRow j i :=
  (by decide +kernel : ∀ (r : Fin 5) (a : Fin 6),
    topMarkingRowValue r (Multiplicative.ofAdd (fun k : Fin (topMarkingRank r) =>
      (Pi.single a (1 : ZMod 2) : Fin 6 → ZMod 2)
        (Fin.castLE (topMarkingRank_le_six r) k))) = rankSixTopMarkingRow r a) j i

private abbrev rankSixTopMarkingBasis (i : Fin 6) : Q₆ :=
  Multiplicative.ofAdd (Pi.single i 1)

private theorem rankSixTopMarkingChange_action {P : Type} [Group P] (S : GroupExtension N₁₆ P Q₆)
    (k : Fin 24) (x : P) (i : Fin 8) (hi : S.conjAct x = topMarkingAut i) :
    (changeKernel (topMarkingFrameAut k) S).conjAct x =
      topMarkingAut (topMarkingPullback k i) := by
  let T := changeKernel (topMarkingFrameAut k) S
  apply MulEquiv.ext
  intro a
  apply T.inl_injective
  rw [T.inl_conjAct_comm]
  change x * S.inl (topMarkingFrameAut k a) * x⁻¹ =
    S.inl (topMarkingFrameAut k (topMarkingAut (topMarkingPullback k i) a))
  rw [← S.inl_conjAct_comm, hi, topMarkingFrame_comm]

/-- The five canonical markings for a noncentral Frattini extension
whose actions fix both elementary coordinates. -/
private theorem rankSixFourTwoTwo_top_marking {P : Type} [Group P]
    (S : GroupExtension N₁₆ P Q₆) (hΦ : S.inl.range = frattini P)
    (hn : ∃ x : P, S.conjAct x ≠ 1)
    (hact : ∀ x a, (S.conjAct x a).toAdd.2 = a.toAdd.2) :
    ∃ (j : Fin 5) (U : GroupExtension N₁₆ P Q₆) (x : Fin 6 → P),
      U.inl.range = frattini P ∧ Function.Bijective (elementaryExtensionWord U x) ∧
      (∀ i, U.conjAct (x i) = topMarkingAut (rankSixTopMarkingRow j i)) ∧
      (j = 0 → ∀ y, U.conjAct y = 1 ∨ U.conjAct y = MulEquiv.inv N₁₆) := by
  classical
  have hex (x : P) : ∃ i, S.conjAct x = topMarkingAut i :=
    topMarkingAut_exists _ (hact x)
  let b (i : Fin 8) : Bool := decide (topMarkingAut i ∈ S.conjAct.range)
  have hzero : b 0 = true := by
    apply decide_eq_true
    rw [topMarkingAut_zero]
    exact S.conjAct.range.one_mem
  have hne : ∃ i, i ≠ 0 ∧ b i = true := by
    obtain ⟨x, hx⟩ := hn
    obtain ⟨i, hi⟩ := hex x
    have hi' : i ≠ 0 := by
      intro hi₀
      exact hx (hi.trans (hi₀.symm ▸ topMarkingAut_zero))
    exact ⟨i, hi', decide_eq_true (MonoidHom.mem_range.mpr ⟨x, hi⟩)⟩
  have hclosed (i j : Fin 8) (hi : b i = true) (hj : b j = true) : b (i ^^^ j) = true := by
    apply decide_eq_true
    rw [topMarkingAut_mul]
    exact S.conjAct.range.mul_mem (of_decide_eq_true hi) (of_decide_eq_true hj)
  let k := (topMarkingTable b).1
  let j := (topMarkingTable b).2
  have hj : ∀ t, b t = true ↔ ∃ v, topMarkingRowValue j v = topMarkingPullback k t :=
    fun t => by
      rw [topMarkingImageTable_check b hzero hne hclosed t]
      exact topMarkingMember_iff j (topMarkingPullback k t)
  let T := changeKernel (topMarkingFrameAut k) S
  let φ := T.quotientActionOfCommKernel
  have hφ (x : P) : φ (T.rightHom x) = T.conjAct x := by
    rw [T.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply]
  have hEq : φ.range = (topMarkingRowHom j).range := by
    ext a
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨x, hx⟩ := T.rightHom_surjective q
      obtain ⟨i, hi⟩ := hex x
      have hb : b i = true := decide_eq_true (MonoidHom.mem_range.mpr ⟨x, hi⟩)
      obtain ⟨v, hv⟩ := (hj i).mp hb
      refine ⟨v, ?_⟩
      change topMarkingAut (topMarkingRowValue j v) = φ q
      rw [hv, ← rankSixTopMarkingChange_action S k x i hi, ← hx, hφ]
    · rintro ⟨v, rfl⟩
      obtain ⟨i, hi⟩ := topMarkingPullback_surjective k (topMarkingRowValue j v)
      have hb : b i = true := (hj i).mpr ⟨v, hi.symm⟩
      obtain ⟨x, hx⟩ := MonoidHom.mem_range.mp (of_decide_eq_true hb)
      refine ⟨T.rightHom x, ?_⟩
      change φ (T.rightHom x) = topMarkingAut (topMarkingRowValue j v)
      rw [hφ, rankSixTopMarkingChange_action S k x i hx, hi]
  let e := MonoidHom.ofInjective (topMarkingRowHom_injective j)
  let u : φ.range ≃* TopMarkingDomain j := (MulEquiv.subgroupCongr hEq).trans e.symm
  obtain ⟨hDim, w, hw⟩ := exists_binary_action_coordinates φ u
  have hw' (i : Fin 6) : φ (w (rankSixTopMarkingBasis i)) = topMarkingAut (rankSixTopMarkingRow j i) := by
    let q := φ.rangeRestrict (w (rankSixTopMarkingBasis i))
    have hq : u q = Multiplicative.ofAdd
        (fun l : Fin (topMarkingRank j) => (Pi.single i (1 : ZMod 2) : Fin 6 → ZMod 2)
          (Fin.castLE hDim l)) :=
      Multiplicative.toAdd.injective (funext (hw (Pi.single i 1)))
    have hback : topMarkingRowHom j (u q) = q.val := by
      change topMarkingRowHom j (e.symm (MulEquiv.subgroupCongr hEq q)) = _
      exact congrArg Subtype.val (e.apply_symm_apply _)
    calc
      _ = topMarkingRowHom j (u q) := hback.symm
      _ = topMarkingAut (rankSixTopMarkingRow j i) := by
        rw [hq]
        exact congrArg topMarkingAut (rankSixTopMarkingRow_basis j hDim i)
  choose x hx using fun i : Fin 6 => T.rightHom_surjective (w (rankSixTopMarkingBasis i))
  let U := remarkExtensionQuotient T w.symm
  have hU (i : Fin 6) : U.rightHom (x i) = rankSixTopMarkingBasis i := by
    change w.symm (T.rightHom (x i)) = _
    rw [hx i, w.symm_apply_apply]
  refine ⟨j, U, x, ?_, elementaryExtensionWord_bijective_of_binary_lifts U x hU, ?_, ?_⟩
  · change T.inl.range = frattini P
    rw [T.range_inl_eq_ker_rightHom]
    change S.rightHom.ker = frattini P
    rw [← S.range_inl_eq_ker_rightHom, hΦ]
  · intro i
    rw [remarkExtensionQuotient_conjAct, T.conjAct_eq_quotientActionOfCommKernel_comp,
      MonoidHom.comp_apply, hx i]
    exact hw' i
  · intro hj0 y
    have hy : T.conjAct y ∈ φ.range := MonoidHom.mem_range.mpr ⟨T.rightHom y, hφ y⟩
    rw [hEq] at hy
    obtain ⟨v, hv⟩ := MonoidHom.mem_range.mp hy
    change topMarkingAut (topMarkingRowValue j v) = T.conjAct y at hv
    rw [remarkExtensionQuotient_conjAct, ← hv]
    rcases topMarkingRowValue_inversion hj0 v with h | h
    · exact Or.inl ((congrArg topMarkingAut h).trans topMarkingAut_zero)
    · exact Or.inr ((congrArg topMarkingAut h).trans topMarkingAut_one)

/-- The rank-five top row followed by a passive sixth coordinate. -/
def rankSixTopRow (k : Fin 4) (i : Fin 6) : Fin 4 :=
  if hi : i.val < 5 then mixedSixteenTopRow k ⟨i.val, hi⟩ else 0

private theorem rankSixTopRow_zero (k : Fin 4) : rankSixTopRow k 0 = 2 :=
  (by decide +kernel : ∀ j : Fin 4, rankSixTopRow j 0 = 2) k

/-- A fixed non-inversion marking for a rank-six action trivial modulo doubles. -/
def RankSixMixedSixteenTopChart (k : Fin 4) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N₁₆ P Q₆) (x : Fin 6 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧
    ∀ i, S.conjAct (x i) = mixedSixteenTopAction (rankSixTopRow k i)

/-- The union of the four top-action charts with an action besides inversion. -/
def RankSixMixedSixteenTopCharts (P : FiniteGrp.{0}) : Prop :=
  ∃ k : Fin 4, RankSixMixedSixteenTopChart k P

private theorem rankSixTopMarkingRow_eq_chart (k : Fin 4) (i : Fin 6) :
    topMarkingAut (rankSixTopMarkingRow k.succ i) = mixedSixteenTopAction (rankSixTopRow k i) := by
  by_cases hi : i.val < 5
  · simpa only [rankSixTopMarkingRow, rankSixTopRow, dite_eq_left hi] using
      topMarkingRow_eq_chart k ⟨i.val, hi⟩
  · simp only [rankSixTopMarkingRow, rankSixTopRow, dite_eq_right hi, topMarkingAut_zero,
      mixedSixteenTopAction_zero]

/-- Cover the nontrivial action images whose elementary coordinates are fixed. -/
theorem rankSixFourTwoTwo_top_chart_cover (P : FiniteGrp.{0})
    (S : GroupExtension N₁₆ P Q₆) (hΦ : S.inl.range = frattini P)
    (ht : ∀ x : P, ∃ (d : ZMod 2) (b : MixedSixteenPlane),
       S.conjAct x = mixedSixteenFullAut d b 0 mixedSixteenPlaneIdentity)
    (hne : ∃ x : P, S.conjAct x ≠ 1) :
    (∃ U : GroupExtension N₁₆ P Q₆, U.inl.range = frattini P ∧
      (∀ x : P, U.conjAct x = 1 ∨ U.conjAct x = MulEquiv.inv N₁₆) ∧
      ∃ x : P, U.conjAct x = MulEquiv.inv N₁₆) ∨ RankSixMixedSixteenTopCharts P := by
  have hy (x : P) (a : N₁₆) : (S.conjAct x a).toAdd.2 = a.toAdd.2 := by
    obtain ⟨d, b, h⟩ := ht x
    rw [h, mixedSixteenFullAut_second]
    simp
  obtain ⟨j, U, x, hU, hx, hmarks, hzero⟩ := rankSixFourTwoTwo_top_marking S hΦ hne hy
  by_cases hj : j = 0
  · subst j
    exact Or.inl ⟨U, hU, hzero rfl, x 0, (hmarks 0).trans topMarkingInversionRow⟩
  · let k : Fin 4 := ⟨j.val - 1, by omega⟩
    have hk : k.succ = j := Fin.ext (by change j.val - 1 + 1 = j.val; omega)
    refine Or.inr ⟨k, U, x, hx, fun i => ?_⟩
    rw [← rankSixTopMarkingRow_eq_chart, hk]
    exact hmarks i

private def smallTopCoefficient (b : N₁₆) : Prop := b.toAdd.1.val < 2

private instance (b : N₁₆) : Decidable (smallTopCoefficient b) :=
  inferInstanceAs (Decidable (b.toAdd.1.val < 2))

private theorem top_lift_square_six {P : Type*} [Group P] (S : GroupExtension N₁₆ P Q₆) (x : P) :
    ∃ a : N₁₆, x ^ 2 = S.inl a := by
  have hm : x ^ 2 ∈ S.rightHom.ker := by
    change S.rightHom (x ^ 2) = 1
    rw [map_pow, rankSixBinaryQuotient_square]
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hm)
  exact ⟨a, ha.symm⟩

private theorem top_lift_swap_six {P : Type*} [Group P] (S : GroupExtension N₁₆ P Q₆) (x y : P) :
    ∃ b : N₁₆, y * x = S.inl b * (x * y) := by
  have hb : y * x * (x * y)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (y * x * (x * y)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom y) (S.rightHom x), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hb)
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

private theorem normalized_top_lifts_six {P : Type*} [Group P] (S : GroupExtension N₁₆ P Q₆)
    (k : Fin 4) (x : Fin 6 → P) (hbij : Function.Bijective (elementaryExtensionWord S x))
    (hx : ∀ i, S.conjAct (x i) = α (rankSixTopRow k i)) :
    ∃ y : Fin 6 → P, Function.Bijective (elementaryExtensionWord S y) ∧
      (∀ i, S.conjAct (y i) = α (rankSixTopRow k i)) ∧ ∀ j ≠ 0,
        ∃ b : N₁₆, y j * y 0 = S.inl b * (y 0 * y j) ∧ smallTopCoefficient b := by
  classical
  have ha : S.conjAct (x 0) = α 2 :=
    (hx 0).trans (congrArg α (rankSixTopRow_zero k))
  have hh (j : Fin 6) : ∃ c b : N₁₆,
      (S.inl c * x j) * x 0 = S.inl b * (x 0 * (S.inl c * x j)) ∧ smallTopCoefficient b := by
    obtain ⟨b, hb⟩ := top_lift_swap_six S (x 0) (x j)
    obtain ⟨c, hc⟩ := top_small_swap b
    exact ⟨c, _, change_activeSwap S _ _ _ ha b c hb, hc⟩
  choose c b hb using hh
  let y (i : Fin 6) := if i = 0 then x i else S.inl (c i) * x i
  have hy (i : Fin 6) : S.rightHom (y i) = S.rightHom (x i) := by
    by_cases hi : i = 0 <;> simp [y, hi, S.rightHom_inl]
  refine ⟨y, elementaryExtensionWord_bijective_congr S x y hy hbij, fun i => ?_, fun j hj => ?_⟩
  · calc
      S.conjAct (y i) = S.conjAct (x i) := by
        simp only [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hy i]
      _ = α (rankSixTopRow k i) := hx i
  · exact ⟨b j, by simpa only [y, ite_eq_right hj, ite_eq_left rfl] using (hb j).1, (hb j).2⟩

private theorem top_norm_read_six {P : Type*} [Group P] (S : GroupExtension N₁₆ P Q₆)
    (x y : P) (i j : Fin 4) (hx : S.conjAct x = α i) (hy : S.conjAct y = α j)
    (a b : N₁₆) (ha : x ^ 2 = S.inl a) (hb : y * x = S.inl b * (x * y)) :
    inversionSixteenParity b + read i b = read j a := by
  have h := extension_square_norm_deviation_of_swap S x y a b ha hb
  rw [hx, hy] at h
  apply tag_injective
  calc
    tag (inversionSixteenParity b + read i b) = (b * b) * tag (read i b) := by
      rw [tag_add, square_eq_tag]
    _ = b * α i b := by
      change (b * b) * tag (read i b) = b * (tag (read i b) * b)
      ac_rfl
    _ = α j a * a⁻¹ := h.symm
    _ = tag (read j a) := by
      change (tag (read j a) * a) * a⁻¹ = _
      rw [mul_inv_cancel_right]

private theorem top_swap_reads_six {P : Type*} [Group P] (S : GroupExtension N₁₆ P Q₆)
    (x y : P) (i j : Fin 4) (hx : S.conjAct x = α i) (hy : S.conjAct y = α j)
    (a c b : N₁₆) (ha : x ^ 2 = S.inl a) (hc : y ^ 2 = S.inl c)
    (hb : y * x = S.inl b * (x * y)) :
    inversionSixteenParity b + read i b = read j a ∧
    inversionSixteenParity b + read j b = read i c := by
  have hb' : x * y = S.inl b⁻¹ * (y * x) := by
    rw [hb, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  refine ⟨top_norm_read_six S x y i j hx hy a b ha hb, ?_⟩
  have h := top_norm_read_six S y x j i hy hx c b⁻¹ hc hb'
  rwa [parity_inv, read_inv] at h

private theorem top_triple_read_six {P : Type*} [Group P] (S : GroupExtension N₁₆ P Q₆)
    (x y z : P) (i j : Fin 4) (hx : S.conjAct x = α 2) (hy : S.conjAct y = α i)
    (hz : S.conjAct z = α j) (a b c : N₁₆)
    (ha : y * x = S.inl a * (x * y)) (hb : z * x = S.inl b * (x * z))
    (hc : z * y = S.inl c * (y * z)) :
    read 2 c = read i b + read j a := by
  have he := extension_triple_swap S x y z a b c ha hb hc
  rw [hx, hy, hz] at he
  have ht : tag (read i b) * (a * b * c) =
      tag (read j a + read 2 c) * (a * b * c) := by
    calc
      _ = c * α i b * a := by
        change _ = c * (tag (read i b) * b) * a
        ac_rfl
      _ = α j a * b * α 2 c := he
      _ = _ := by
        change (tag (read j a) * a) * b * (tag (read 2 c) * c) = _
        rw [tag_add]
        ac_rfl
  have hread := tag_injective (mul_right_cancel ht)
  rw [hread, add_comm (read j a) (read 2 c), add_assoc, CharTwo.add_self_eq_zero, add_zero]

private def rankSixSquareCode (k : Fin 4) (i : Fin 6) (a : N₁₆) : Prop :=
  read (rankSixTopRow k i) a = 0 ∧ (k = 1 ∧ i = 1 → read 2 a = 0)

private def rankSixFirstCode (k : Fin 4) (j : Fin 6) (r s : ZMod 2) (b : N₁₆) : Prop :=
  if j = 0 then b = 1 else
    smallTopCoefficient b ∧ inversionSixteenParity b + read 2 b = r ∧
      inversionSixteenParity b + read (rankSixTopRow k j) b = s

private def rankSixRestCode (k : Fin 4) (p : ElementarySwapPosition (Fin 6)) (u v w : ZMod 2) (b : N₁₆) : Prop :=
  inversionSixteenParity b + read (rankSixTopRow k p.val.1) b = u ∧
  inversionSixteenParity b + read (rankSixTopRow k p.val.2) b = v ∧ read 2 b = w ∧
  (rankSixTopRow k p.val.1 = 0 ∧ rankSixTopRow k p.val.2 = 0 → ∀ i : Fin 6, read (rankSixTopRow k i) b = 0)

private instance (k : Fin 4) (i : Fin 6) (a : N₁₆) : Decidable (rankSixSquareCode k i a) := by
  unfold rankSixSquareCode
  infer_instance

private instance (k : Fin 4) (i : Fin 6) (r s : ZMod 2) (a : N₁₆) : Decidable (rankSixFirstCode k i r s a) := by
  unfold rankSixFirstCode
  infer_instance

private instance (k : Fin 4) (p : ElementarySwapPosition (Fin 6)) (u v w : ZMod 2) (a : N₁₆) :
    Decidable (rankSixRestCode k p u v w a) := by
  unfold rankSixRestCode
  infer_instance

private abbrev rankSixSquares (k : Fin 4) := (i : Fin 6) → {a : N₁₆ // rankSixSquareCode k i a}

private abbrev rankSixFirstSwaps (k : Fin 4) (s : rankSixSquares k) :=
  (j : Fin 6) → {b : N₁₆ //
    rankSixFirstCode k j (read (rankSixTopRow k j) (s 0)) (read 2 (s j)) b}

private abbrev rankSixMarkedCode (k : Fin 4) := Σ s : rankSixSquares k, rankSixFirstSwaps k s

private def rankSixRestSet (k : Fin 4) (c : rankSixMarkedCode k) (p : ElementarySwapPosition (Fin 6)) : Set N₁₆ :=
  {b | rankSixRestCode k p
    (read (rankSixTopRow k p.val.2) (c.1 p.val.1))
    (read (rankSixTopRow k p.val.1) (c.1 p.val.2))
    (read (rankSixTopRow k p.val.1) (c.2 p.val.2) + read (rankSixTopRow k p.val.2) (c.2 p.val.1)) b}

private def rankSixCompleteTopChart (k : Fin 4) (c : rankSixMarkedCode k) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N₁₆ P Q₆) (y : Fin 6 → P),
    Function.Bijective (elementaryExtensionWord S y) ∧
    (∀ i, S.conjAct (y i) = α (rankSixTopRow k i)) ∧ (∀ i, y i ^ 2 = S.inl (c.1 i)) ∧
    (∀ j ≠ 0, y j * y 0 = S.inl (c.2 j) * (y 0 * y j)) ∧
    ∀ p : ElementarySwapPosition (Fin 6), p.val.1 ≠ 0 →
      ∃ b : rankSixRestSet k c p, y p.val.2 * y p.val.1 = S.inl b * (y p.val.1 * y p.val.2)

private theorem complete_top_chart_cover_six (k : Fin 4) {P : FiniteGrp.{0}}
    (h : RankSixMixedSixteenTopChart k P) : ∃ c, rankSixCompleteTopChart k c P := by
  classical
  obtain ⟨S, x, hbij, hx⟩ := h
  obtain ⟨y, hbij', hy, hsw⟩ := normalized_top_lifts_six S k x hbij hx
  choose a ha using fun i : Fin 6 => top_lift_square_six S (y i)
  have hs (i : Fin 6) : rankSixSquareCode k i (a i) := by
    constructor
    · apply (topAction_fixed_iff _ _).mp
      rw [← hy i]
      exact fixed_square_of_active_lift S (y i) (a i) (ha i)
    · rintro ⟨hk, hi⟩
      subst k
      subst i
      obtain ⟨b, hb⟩ := top_lift_swap_six S (y 0) (y 1)
      have hn := (top_swap_reads_six S _ _ _ _ (hy 0) (hy 1) _ _ _ (ha 0) (ha 1) hb).2
      change inversionSixteenParity b + inversionSixteenParity b = read 2 (a 1) at hn
      rw [CharTwo.add_self_eq_zero] at hn
      exact hn.symm
  let s : rankSixSquares k := fun i => ⟨a i, hs i⟩
  have hf (j : Fin 6) : ∃ b : N₁₆,
      rankSixFirstCode k j (read (rankSixTopRow k j) (s 0)) (read 2 (s j)) b ∧
      (j ≠ 0 → y j * y 0 = S.inl b * (y 0 * y j)) := by
    by_cases hj : j = 0
    · subst j
      exact ⟨1, by simp [rankSixFirstCode], by simp⟩
    · obtain ⟨b, hb, hbn⟩ := hsw j hj
      have hreads := top_swap_reads_six S _ _ _ _ (hy 0) (hy j) _ _ _ (ha 0) (ha j) hb
      rw [rankSixTopRow_zero] at hreads
      refine ⟨b, ?_, fun _ => hb⟩
      rw [rankSixFirstCode, ite_eq_right hj]
      exact ⟨hbn, hreads⟩
  choose t ht using hf
  let c : rankSixMarkedCode k := ⟨s, fun j => ⟨t j, (ht j).1⟩⟩
  have hzero : S.conjAct (y 0) = α 2 :=
    (hy 0).trans (congrArg α (rankSixTopRow_zero k))
  refine ⟨c, S, y, hbij', hy, ha, fun j hj => (ht j).2 hj, fun p hi => ?_⟩
  let i := p.val.1
  let j := p.val.2
  have hj : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
  obtain ⟨b, hb⟩ := top_lift_swap_six S (y i) (y j)
  refine ⟨⟨b, ?_⟩, hb⟩
  change rankSixRestCode k p (read (rankSixTopRow k j) (a i)) (read (rankSixTopRow k i) (a j))
    (read (rankSixTopRow k i) (t j) + read (rankSixTopRow k j) (t i)) b
  have hr := top_swap_reads_six S _ _ _ _ (hy i) (hy j) _ _ _ (ha i) (ha j) hb
  have ht' := top_triple_read_six S _ _ _ _ _ hzero (hy i) (hy j) _ _ _
    ((ht i).2 hi) ((ht j).2 hj) hb
  refine ⟨hr.1, hr.2, ht', fun hh l => ?_⟩
  have hip : S.conjAct (y i) = 1 := by
    rw [hy, hh.1]
    exact mixedSixteenTopAction_zero
  have hjp : S.conjAct (y j) = 1 := by
    rw [hy, hh.2]
    exact mixedSixteenTopAction_zero
  have hfixed := fixed_swap_of_passive_lifts S (y l) (y i) (y j) hip hjp b hb
  rw [hy l] at hfixed
  exact (topAction_fixed_iff _ _).mp hfixed

private def rankSixSquareBudget (k : Fin 4) (i : Fin 6) : ℕ :=
  if rankSixTopRow k i = 0 then 16 else if k = 1 ∧ i = 1 then 4 else 8

private def rankSixFirstBudget (k : Fin 4) (j : Fin 6) : ℕ :=
  if j = 0 then 1 else if rankSixTopRow k j = 1 then 4 else 2

private def rankSixRestBudget (k : Fin 4) (p : ElementarySwapPosition (Fin 6)) : ℕ :=
  if p.val.1 = 0 then 1
  else if rankSixTopRow k p.val.1 = 0 ∧ rankSixTopRow k p.val.2 = 0 then if 2 ≤ k.val then 2 else 4
  else if rankSixTopRow k p.val.1 = 3 ∧ rankSixTopRow k p.val.2 = 0 then 2 else 4

private theorem card_squareCode_le_six (k : Fin 4) (i : Fin 6) :
    Nat.card {a : N₁₆ // rankSixSquareCode k i a} ≤ rankSixSquareBudget k i := by
  rw [Nat.card_eq_fintype_card]
  exact (by decide +kernel : ∀ (l : Fin 4) (j : Fin 6),
    Fintype.card {a : N₁₆ // rankSixSquareCode l j a} ≤ rankSixSquareBudget l j) k i

private theorem card_firstCode_le_six (k : Fin 4) (j : Fin 6) (r s : ZMod 2) :
    Nat.card {a : N₁₆ // rankSixFirstCode k j r s a} ≤ rankSixFirstBudget k j := by
  rw [Nat.card_eq_fintype_card]
  exact (by decide +kernel : ∀ (l : Fin 4) (i : Fin 6) (u v : ZMod 2),
    Fintype.card {a : N₁₆ // rankSixFirstCode l i u v a} ≤ rankSixFirstBudget l i) k j r s

private theorem card_restCode_le_six (k : Fin 4) (p : ElementarySwapPosition (Fin 6))
    (h : p.val.1 ≠ 0) (u v w : ZMod 2) :
    Nat.card {a : N₁₆ // rankSixRestCode k p u v w a} ≤ rankSixRestBudget k p := by
  rw [Nat.card_eq_fintype_card]
  exact (by decide +kernel : ∀ (l : Fin 4) (q : ElementarySwapPosition (Fin 6)),
    q.val.1 ≠ 0 → ∀ (a b c : ZMod 2),
    Fintype.card {d : N₁₆ // rankSixRestCode l q a b c d} ≤ rankSixRestBudget l q) k p h u v w

private theorem card_markedCode_le_six (k : Fin 4) :
    Nat.card (rankSixMarkedCode k) ≤ (∏ i : Fin 6, rankSixSquareBudget k i) * ∏ j : Fin 6, rankSixFirstBudget k j := by
  classical
  let : Fintype (rankSixSquares k) := Fintype.ofFinite _
  have hs : Nat.card (rankSixSquares k) ≤ ∏ i : Fin 6, rankSixSquareBudget k i := by
    change Nat.card ((i : Fin 6) → {a : N₁₆ // rankSixSquareCode k i a}) ≤ _
    rw [Nat.card_pi]
    exact Finset.prod_le_prod fun i _ => card_squareCode_le_six k i
  have hf (s : rankSixSquares k) : Nat.card (rankSixFirstSwaps k s) ≤ ∏ j : Fin 6, rankSixFirstBudget k j := by
    change Nat.card ((j : Fin 6) → {b : N₁₆ //
      rankSixFirstCode k j (read (rankSixTopRow k j) (s 0)) (read 2 (s j)) b}) ≤ _
    rw [Nat.card_pi]
    exact Finset.prod_le_prod fun j _ => card_firstCode_le_six k j _ _
  calc
    _ = ∑ s : rankSixSquares k, Nat.card (rankSixFirstSwaps k s) := Nat.card_sigma
    _ ≤ ∑ _s : rankSixSquares k, ∏ j : Fin 6, rankSixFirstBudget k j := Finset.sum_le_sum fun s _ => hf s
    _ = Nat.card (rankSixSquares k) * ∏ j : Fin 6, rankSixFirstBudget k j := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
      rfl
    _ ≤ _ := Nat.mul_le_mul_right _ hs

private theorem completeTopChart_le_six (k : Fin 4) (c : rankSixMarkedCode k) (n : ℕ) :
    gWith (rankSixCompleteTopChart k c) n ≤ ∏ p : ElementarySwapPosition (Fin 6), rankSixRestBudget k p := by
  classical
  let A (i : Fin 6) : Set N₁₆ := {(c.1 i).val}
  let B (p : ElementarySwapPosition (Fin 6)) : Set N₁₆ :=
    if p.val.1 = 0 then {(c.2 p.val.2).val} else rankSixRestSet k c p
  have h := gWith_elementary_extension_chart_le (rankSixCompleteTopChart k c) n
    (fun i => α (rankSixTopRow k i)) A B (by
      intro P _ h
      obtain ⟨S, y, hbij, hy, ha, hfirst, hrest⟩ := h
      refine ⟨S, y, hbij, hy, fun i => ⟨⟨_, by simp [A]⟩, ha i⟩, fun p => ?_⟩
      by_cases hi : p.val.1 = 0
      · have hj : p.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
        refine ⟨⟨c.2 p.val.2, by simp [B, hi]⟩, ?_⟩
        simpa only [hi] using hfirst p.val.2 hj
      · obtain ⟨b, hb⟩ := hrest p hi
        exact ⟨⟨b, by simpa only [B, ite_eq_right hi] using b.property⟩, hb⟩)
  have hA (i : Fin 6) : Nat.card (A i) = 1 := by
    rw [Nat.card_coe_set_eq]
    exact Set.ncard_singleton _
  have hB (p : ElementarySwapPosition (Fin 6)) : Nat.card (B p) ≤ rankSixRestBudget k p := by
    by_cases hi : p.val.1 = 0
    · simp only [B, rankSixRestBudget, ite_eq_left hi]
      rw [Nat.card_coe_set_eq, Set.ncard_singleton]
    · simp only [B, ite_eq_right hi]
      exact card_restCode_le_six k p hi _ _ _
  simp only [hA, prod_const_one, one_mul] at h
  exact h.trans (Finset.prod_le_prod fun p _ => hB p)

/-- Sizes of the four independent square and swap budgets. -/
private def rankSixMixedSixteenTopBudget (k : Fin 4) : ℕ := ![2 ^ 48, 2 ^ 47, 2 ^ 37, 2 ^ 41] k

private theorem top_budgets_fit_six (k : Fin 4) :
    ((∏ i : Fin 6, rankSixSquareBudget k i) * ∏ j : Fin 6, rankSixFirstBudget k j) *
      (∏ p : ElementarySwapPosition (Fin 6), rankSixRestBudget k p) ≤ rankSixMixedSixteenTopBudget k := by
  exact (by decide +kernel : ∀ l : Fin 4,
    ((∏ i : Fin 6, rankSixSquareBudget l i) * ∏ j : Fin 6, rankSixFirstBudget l j) *
      (∏ p : ElementarySwapPosition (Fin 6), rankSixRestBudget l p) ≤ rankSixMixedSixteenTopBudget l) k

/-- A fixed non-inversion top-row chart contributes at most its budget. -/
private theorem gWith_rank_six_mixed_sixteen_top_chart_le (k : Fin 4) (n : ℕ) :
    gWith (RankSixMixedSixteenTopChart k) n ≤ rankSixMixedSixteenTopBudget k := by
  classical
  let : Fintype (rankSixMarkedCode k) := Fintype.ofFinite _
  have h := Higman.gWith_le_sum_of_order_cover (rankSixCompleteTopChart k)
    (P := RankSixMixedSixteenTopChart k) (n := n) (fun _ _ h => complete_top_chart_cover_six k h)
  calc
    _ ≤ ∑ c : rankSixMarkedCode k, gWith (rankSixCompleteTopChart k c) n := h
    _ ≤ ∑ _c : rankSixMarkedCode k, ∏ p : ElementarySwapPosition (Fin 6), rankSixRestBudget k p :=
      Finset.sum_le_sum fun c _ => completeTopChart_le_six k c n
    _ = Nat.card (rankSixMarkedCode k) * ∏ p : ElementarySwapPosition (Fin 6), rankSixRestBudget k p := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
      rfl
    _ ≤ ((∏ i : Fin 6, rankSixSquareBudget k i) * ∏ j : Fin 6, rankSixFirstBudget k j) *
         ∏ p : ElementarySwapPosition (Fin 6), rankSixRestBudget k p :=
      Nat.mul_le_mul_right _ (card_markedCode_le_six k)
    _ ≤ _ := top_budgets_fit_six k

/-- The four non-inversion charts with trivial projected action
contribute at most 424,548,927,275,008 classes. -/
theorem gWith_rank_six_mixed_sixteen_top_charts_le (n : ℕ) :
    gWith RankSixMixedSixteenTopCharts n ≤ 424548927275008 := by
  have h := Higman.gWith_le_sum_of_order_cover RankSixMixedSixteenTopChart
    (P := RankSixMixedSixteenTopCharts) (n := n) (fun _ _ h => h)
  calc
    _ ≤ ∑ k : Fin 4, gWith (RankSixMixedSixteenTopChart k) n := h
    _ ≤ ∑ k : Fin 4, rankSixMixedSixteenTopBudget k :=
      Finset.sum_le_sum fun k _ => gWith_rank_six_mixed_sixteen_top_chart_le k n
    _ = _ := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.rankSixFourTwoTwo_top_chart_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rankSixFourTwoTwo_top_chart_cover

/-- info: 'Erdos1160.gWith_rank_six_mixed_sixteen_top_charts_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_rank_six_mixed_sixteen_top_charts_le
