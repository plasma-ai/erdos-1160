module

public import Erdos1160.AbelianExtensionTripleSwap
public import Erdos1160.RankFiveMixedSixteenInversionCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.Tactic.Abel
import all Erdos1160.NormalizedElementaryActiveExtension

/-!
# Rank-five mixed charts with two independent projected actions

On the elementary coordinates, the first two actions add independent
linear functionals to coordinate zero. Translating each remaining lift
normalizes its swaps against both of those actions.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

local notation "N₁₆" => InversionMixedKernelSixteen
local notation "Q₅" => RankFiveInversionBinaryQuotient

local instance projectedChartFintype : Fintype N₁₆ :=
  inferInstanceAs (Fintype (ZMod 4 × (Fin 2 → ZMod 2)))
local instance projectedChartDecidableEq : DecidableEq N₁₆ :=
  inferInstanceAs (DecidableEq (ZMod 4 × (Fin 2 → ZMod 2)))

/-- The functional added to the first elementary coordinate. -/
def rankFiveMixedProjectedRead (i : Fin 5) (a : N₁₆) : ZMod 2 :=
  if i = 0 then inversionSixteenParity a else if i = 1 then a.toAdd.2 1 else 0

private abbrev read := rankFiveMixedProjectedRead
private def line (a : N₁₆) : ZMod 2 := a.toAdd.2 0

private theorem read_inv (i : Fin 5) (a : N₁₆) : read i a⁻¹ = read i a :=
  (by decide +kernel : ∀ (j : Fin 5) (b : N₁₆), read j b⁻¹ = read j b) i a

private def squareCode (i : Fin 5) (a : N₁₆) : Prop :=
  if i = 0 then read 0 a = 0 else if i = 1 then read 1 a = 0 else read 0 a = 0 ∧ read 1 a = 0

private def swapCode (s₀ s₁ : ZMod 2) (p : ElementarySwapPosition (Fin 5)) (b : N₁₆) : Prop :=
  if p.val.1 = 0 then
    if p.val.2 = 1 then read 0 b = s₀ ∧ read 1 b = s₁ else read 0 b = 0 ∧ line b = 0
  else if p.val.1 = 1 then read 1 b = 0 ∧ line b = 0
  else read 0 b = 0 ∧ read 1 b = 0

private instance (i : Fin 5) (a : N₁₆) : Decidable (squareCode i a) := by
  unfold squareCode
  infer_instance

private instance (a b : ZMod 2) (p : ElementarySwapPosition (Fin 5)) (c : N₁₆) :
    Decidable (swapCode a b p c) := by
  unfold swapCode
  infer_instance

private theorem projected_lift_square {P : Type*} [Group P] (S : GroupExtension N₁₆ P Q₅) (x : P) :
    ∃ a : N₁₆, x ^ 2 = S.inl a := by
  have hm : x ^ 2 ∈ S.rightHom.ker := by
    change S.rightHom (x ^ 2) = 1
    rw [map_pow, rankFiveInversionBinaryQuotient_square]
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hm)
  exact ⟨a, ha.symm⟩

private theorem projected_lift_swap {P : Type*} [Group P] (S : GroupExtension N₁₆ P Q₅) (x y : P) :
    ∃ b : N₁₆, y * x = S.inl b * (x * y) := by
  have hb : y * x * (x * y)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (y * x * (x * y)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom y) (S.rightHom x), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hb)
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

private theorem projected_normalization_seed :
    ∀ (r s : ZMod 2), ∃ a : N₁₆, read 0 a = r ∧ read 1 a = s := by
  decide +kernel

private theorem normalized_projected_lifts {P : Type*} [Group P] (S : GroupExtension N₁₆ P Q₅)
    (α : Fin 5 → MulAut N₁₆) (x : Fin 5 → P) (hbij : Function.Bijective (elementaryExtensionWord S x))
    (hx : ∀ i, S.conjAct (x i) = α i)
    (hα : ∀ i a, line (α i a) = line a + read i a) :
    ∃ y : Fin 5 → P, Function.Bijective (elementaryExtensionWord S y) ∧
      (∀ i, S.conjAct (y i) = α i) ∧ ∀ i j : Fin 5, (i = 0 ∨ i = 1) → j ≠ 0 → j ≠ 1 →
        ∃ b : N₁₆, y j * y i = S.inl b * (y i * y j) ∧ line b = 0 := by
  classical
  have hsw (j : Fin 5) : ∃ c : N₁₆,
      ∀ i : Fin 5, i = 0 ∨ i = 1 → ∃ b : N₁₆,
        (S.inl c * x j) * x i = S.inl b * (x i * (S.inl c * x j)) ∧ line b = 0 := by
    obtain ⟨b₀, hb₀⟩ := projected_lift_swap S (x 0) (x j)
    obtain ⟨b₁, hb₁⟩ := projected_lift_swap S (x 1) (x j)
    obtain ⟨c, hc₀, hc₁⟩ := projected_normalization_seed (line b₀) (line b₁)
    refine ⟨c, fun i hi => ?_⟩
    have hline (i : Fin 5) (b : N₁₆) (hc : read i c = line b) :
        line (c * (α i c)⁻¹ * b) = 0 := by
      change line c + -(line (α i c)) + line b = 0
      rw [hα, hc]
      abel
    rcases hi with rfl | rfl
    · exact ⟨_, change_activeSwap S _ _ _ (hx 0) b₀ c hb₀, hline 0 b₀ hc₀⟩
    · exact ⟨_, change_activeSwap S _ _ _ (hx 1) b₁ c hb₁, hline 1 b₁ hc₁⟩
  choose c hc using hsw
  let y (i : Fin 5) := if i = 0 ∨ i = 1 then x i else S.inl (c i) * x i
  have hy (i : Fin 5) : S.rightHom (y i) = S.rightHom (x i) := by
    by_cases hi : i = 0 ∨ i = 1 <;> simp [y, hi, S.rightHom_inl]
  refine ⟨y, elementaryExtensionWord_bijective_congr S x y hy hbij, fun i => ?_, fun i j hi hj₀ hj₁ => ?_⟩
  · calc
      S.conjAct (y i) = S.conjAct (x i) := by
        simp only [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hy i]
      _ = α i := hx i
  · simpa only [y, ite_eq_left hi, ite_eq_right (not_or.mpr ⟨hj₀, hj₁⟩)] using hc j i hi

private theorem projected_swap_norm_read {P : Type*} [Group P] (S : GroupExtension N₁₆ P Q₅)
    (α : Fin 5 → MulAut N₁₆) (y : Fin 5 → P) (hy : ∀ i, S.conjAct (y i) = α i)
    (hα : ∀ i a, line (α i a) = line a + read i a)
    (i j : Fin 5) (a b : N₁₆)
    (ha : y i ^ 2 = S.inl a) (hb : y j * y i = S.inl b * (y i * y j)) :
    read i b = read j a := by
  have h := congrArg line (extension_square_norm_deviation_of_swap S (y i) (y j) a b ha hb)
  change line (S.conjAct (y j) a) + -(line a) = line b + line (S.conjAct (y i) b) at h
  rw [hy j, hy i, hα, hα] at h
  have hl : line a + read j a + -line a = read j a := by abel
  rw [hl, ← add_assoc, CharTwo.add_self_eq_zero, zero_add] at h
  exact h.symm

private theorem projected_square_code {P : Type*} [Group P] (S : GroupExtension N₁₆ P Q₅)
    (α : Fin 5 → MulAut N₁₆) (y : Fin 5 → P) (hy : ∀ i, S.conjAct (y i) = α i)
    (hα : ∀ i a, line (α i a) = line a + read i a)
    (i : Fin 5) (a : N₁₆) (ha : y i ^ 2 = S.inl a) : squareCode i a := by
  have h := congrArg line (fixed_square_of_active_lift S (y i) a ha)
  rw [hy i, hα] at h
  have hf : read i a = 0 := add_left_cancel (h.trans (add_zero _).symm)
  by_cases hi₀ : i = 0
  · subst i
    exact hf
  · by_cases hi₁ : i = 1
    · subst i
      exact hf
    · have hzero (j : Fin 5) : read j a = 0 := by
        obtain ⟨b, hb⟩ := projected_lift_swap S (y i) (y j)
        have hread := projected_swap_norm_read S α y hy hα i j a b ha hb
        simpa only [read, rankFiveMixedProjectedRead, ite_eq_right hi₀, ite_eq_right hi₁] using hread.symm
      simp only [squareCode, ite_eq_right hi₀, ite_eq_right hi₁]
      exact ⟨hzero 0, hzero 1⟩

private theorem projected_swap_two_reads {P : Type*} [Group P] (S : GroupExtension N₁₆ P Q₅)
    (α : Fin 5 → MulAut N₁₆) (y : Fin 5 → P) (hy : ∀ i, S.conjAct (y i) = α i)
    (hα : ∀ i a, line (α i a) = line a + read i a)
    (i j : Fin 5) (a c b : N₁₆)
    (ha : y i ^ 2 = S.inl a) (hc : y j ^ 2 = S.inl c)
    (hb : y j * y i = S.inl b * (y i * y j)) :
    read i b = read j a ∧ read j b = read i c := by
  have hr : y i * y j = S.inl b⁻¹ * (y j * y i) := by
    rw [hb, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  refine ⟨projected_swap_norm_read S α y hy hα i j a b ha hb, ?_⟩
  have h := projected_swap_norm_read S α y hy hα j i c b⁻¹ hc hr
  rwa [read_inv] at h

private theorem projected_joint_swap {P : Type*} [Group P] (S : GroupExtension N₁₆ P Q₅)
    (α : Fin 5 → MulAut N₁₆) (y : Fin 5 → P) (hy : ∀ i, S.conjAct (y i) = α i)
    (hα : ∀ i a, line (α i a) = line a + read i a)
    (k i j : Fin 5) (hi₀ : i ≠ 0) (hi₁ : i ≠ 1) (hj₀ : j ≠ 0) (hj₁ : j ≠ 1)
    (c : N₁₆) (hc : y j * y i = S.inl c * (y i * y j)) : read k c = 0 := by
  obtain ⟨a, ha⟩ := projected_lift_swap S (y k) (y i)
  obtain ⟨b, hb⟩ := projected_lift_swap S (y k) (y j)
  have hh := congrArg line (extension_triple_swap S (y k) (y i) (y j) a b c ha hb hc)
  change line c + line (S.conjAct (y i) b) + line a =
    line (S.conjAct (y j) a) + line b + line (S.conjAct (y k) c) at hh
  rw [hy i, hy j, hy k, hα, hα, hα] at hh
  have hi : read i b = 0 := by simp [read, rankFiveMixedProjectedRead, hi₀, hi₁]
  have hj : read j a = 0 := by simp [read, rankFiveMixedProjectedRead, hj₀, hj₁]
  rw [hi, hj, add_zero, add_zero] at hh
  have he : line a + line b + (line c + read k c) =
      line c + line b + line a + read k c := by abel
  rw [he] at hh
  exact (add_left_cancel ((add_zero _).trans hh)).symm

private abbrev SquareCodes := (i : Fin 5) → {a : N₁₆ // squareCode i a}

private def CompleteProjectedChart (α : Fin 5 → MulAut N₁₆) (s : SquareCodes) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N₁₆ P Q₅) (y : Fin 5 → P),
    Function.Bijective (elementaryExtensionWord S y) ∧ (∀ i, S.conjAct (y i) = α i) ∧
    (∀ i, y i ^ 2 = S.inl (s i)) ∧ ∀ p : ElementarySwapPosition (Fin 5),
      ∃ b : N₁₆, y p.val.2 * y p.val.1 = S.inl b * (y p.val.1 * y p.val.2) ∧
        swapCode (read 1 (s 0)) (read 0 (s 1)) p b

private theorem normalized_projected_chart_cover
    (α : Fin 5 → MulAut N₁₆) (hα : ∀ i a, line (α i a) = line a + read i a)
    {P : FiniteGrp.{0}} (S : GroupExtension N₁₆ P Q₅) (x : Fin 5 → P)
    (hbij : Function.Bijective (elementaryExtensionWord S x)) (hx : ∀ i, S.conjAct (x i) = α i) :
    ∃ s : SquareCodes, CompleteProjectedChart α s P := by
  obtain ⟨y, hbij', hy, hsw⟩ := normalized_projected_lifts S α x hbij hx hα
  choose a ha using fun i : Fin 5 => projected_lift_square S (y i)
  let s : SquareCodes := fun i => ⟨a i, projected_square_code S α y hy hα i (a i) (ha i)⟩
  refine ⟨s, S, y, hbij', hy, ha, fun p => ?_⟩
  let i := p.val.1
  let j := p.val.2
  have hj₀ : j ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
  have hj₁ (hi : i ≠ 0) : j ≠ 1 := by
    intro hj
    have hh : i < j := p.property
    rw [hj] at hh
    exact hi (by omega)
  change ∃ b : N₁₆, y j * y i = S.inl b * (y i * y j) ∧
    swapCode (read 1 (a 0)) (read 0 (a 1)) p b
  by_cases hi₀ : i = 0
  · by_cases hj : j = 1
    · obtain ⟨b, hb⟩ := projected_lift_swap S (y i) (y j)
      refine ⟨b, hb, ?_⟩
      have hread := projected_swap_two_reads S α y hy hα i j (a i) (a j) b (ha i) (ha j) hb
      change p.val.1 = 0 at hi₀
      change p.val.2 = 1 at hj
      simp only [swapCode, ite_eq_left hi₀, ite_eq_left hj]
      simpa only [i, j, hi₀, hj] using hread
    · obtain ⟨b, hb, hbn⟩ := hsw i j (Or.inl hi₀) hj₀ hj
      refine ⟨b, hb, ?_⟩
      have hread := projected_swap_norm_read S α y hy hα i j (a i) b (ha i) hb
      change p.val.1 = 0 at hi₀
      change p.val.2 ≠ 0 at hj₀
      change p.val.2 ≠ 1 at hj
      simp only [swapCode, ite_eq_left hi₀, ite_eq_right hj]
      exact ⟨by simpa only [i, j, hi₀, read, rankFiveMixedProjectedRead, ite_eq_right hj₀,
        ite_eq_right hj, ite_eq_left rfl] using hread, hbn⟩
  · have hj₁ := hj₁ hi₀
    by_cases hi₁ : i = 1
    · obtain ⟨b, hb, hbn⟩ := hsw i j (Or.inr hi₁) hj₀ hj₁
      refine ⟨b, hb, ?_⟩
      have hread := projected_swap_norm_read S α y hy hα i j (a i) b (ha i) hb
      change p.val.1 ≠ 0 at hi₀
      change p.val.1 = 1 at hi₁
      change p.val.2 ≠ 0 at hj₀
      change p.val.2 ≠ 1 at hj₁
      simp only [swapCode, ite_eq_right hi₀, ite_eq_left hi₁]
      exact ⟨by simpa only [i, j, hi₁, read, rankFiveMixedProjectedRead, ite_eq_right hj₀,
        ite_eq_right hj₁, ite_eq_left rfl] using hread, hbn⟩
    · obtain ⟨b, hb⟩ := projected_lift_swap S (y i) (y j)
      refine ⟨b, hb, ?_⟩
      change p.val.1 ≠ 0 at hi₀
      change p.val.1 ≠ 1 at hi₁
      simp only [swapCode, ite_eq_right hi₀, ite_eq_right hi₁]
      exact ⟨projected_joint_swap S α y hy hα 0 i j hi₀ hi₁ hj₀ hj₁ b hb,
        projected_joint_swap S α y hy hα 1 i j hi₀ hi₁ hj₀ hj₁ b hb⟩

private theorem squareCodes_card : Nat.card SquareCodes = 2 ^ 12 := by
  change Nat.card ((i : Fin 5) → {a : N₁₆ // squareCode i a}) = _
  rw [Nat.card_pi]
  simp only [Nat.card_eq_fintype_card]
  decide +kernel

private theorem swapCodes_card (s₀ s₁ : ZMod 2) :
    (∏ p : ElementarySwapPosition (Fin 5), Nat.card {b : N₁₆ // swapCode s₀ s₁ p b}) = 2 ^ 20 := by
  simp only [Nat.card_eq_fintype_card]
  exact (by decide +kernel : ∀ r t : ZMod 2,
    (∏ p : ElementarySwapPosition (Fin 5), Fintype.card {b : N₁₆ // swapCode r t p b}) = 2 ^ 20) s₀ s₁

private theorem completeProjectedChart_le (α : Fin 5 → MulAut N₁₆) (s : SquareCodes) (n : ℕ) :
    gWith (CompleteProjectedChart α s) n ≤ 2 ^ 20 := by
  let A (i : Fin 5) : Set N₁₆ := {(s i).val}
  let B (p : ElementarySwapPosition (Fin 5)) : Set N₁₆ := {b | swapCode (read 1 (s 0)) (read 0 (s 1)) p b}
  have h := gWith_elementary_extension_chart_le (CompleteProjectedChart α s) n α A B (by
    intro P _ h
    obtain ⟨S, y, hb, hy, ha, hsw⟩ := h
    refine ⟨S, y, hb, hy, fun i => ⟨⟨s i, by simp [A]⟩, ha i⟩, fun p => ?_⟩
    obtain ⟨b, hb', hc⟩ := hsw p
    exact ⟨⟨b, hc⟩, hb'⟩)
  have hA (i : Fin 5) : Nat.card (A i) = 1 := by
    rw [Nat.card_coe_set_eq]
    exact Set.ncard_singleton _
  simp only [hA, prod_const_one, one_mul] at h
  exact h.trans (swapCodes_card (read 1 (s 0)) (read 0 (s 1))).le

/-- With two independent projected actions and the other three projected actions zero,
a fixed marked chart uses at most thirty-two bits. -/
theorem gWith_rank_five_mixed_sixteen_projected_chart_le (P : FiniteGrp.{0} → Prop) (n : ℕ)
    (α : Fin 5 → MulAut N₁₆)
    (hα : ∀ i a, (α i a).toAdd.2 0 = a.toAdd.2 0 + rankFiveMixedProjectedRead i a)
    (hP : ∀ E : FiniteGrp.{0}, Nat.card E = n → P E →
      ∃ (S : GroupExtension N₁₆ E Q₅) (x : Fin 5 → E),
        Function.Bijective (elementaryExtensionWord S x) ∧ ∀ i, S.conjAct (x i) = α i) :
    gWith P n ≤ 2 ^ 32 := by
  let : Fintype SquareCodes := Fintype.ofFinite _
  have h := Higman.gWith_le_sum_of_order_cover (CompleteProjectedChart α) (P := P) (n := n)
    (fun E hE hPE => by
      obtain ⟨S, x, hbij, hx⟩ := hP E hE hPE
      exact normalized_projected_chart_cover α hα S x hbij hx)
  calc
    _ ≤ ∑ s : SquareCodes, gWith (CompleteProjectedChart α s) n := h
    _ ≤ ∑ _s : SquareCodes, 2 ^ 20 := sum_le_sum fun s _ => completeProjectedChart_le α s n
    _ = _ := by rw [sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, squareCodes_card]; decide +kernel

end Erdos1160

/-- info: 'Erdos1160.gWith_rank_five_mixed_sixteen_projected_chart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_rank_five_mixed_sixteen_projected_chart_le
