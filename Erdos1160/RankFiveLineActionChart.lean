module

public import Erdos1160.ElementaryExtensionChartCount
import Erdos1160.ActiveSwapFixedSquare
import all Erdos1160.CommonFixedFrattiniChart
import all Erdos1160.CoupledActiveExtension
import all Erdos1160.NormalizedElementaryActiveExtension

/-!
# Rank-five charts with a common line of action

Changing a passive lift by a kernel element normalizes its swap against each
active lift independently. Passive squares and swaps are jointly fixed.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

/-- The elementary abelian kernel of order sixteen. -/
abbrev RankFiveLineKernel := Multiplicative (Fin 4 → ZMod 2)

/-- The binary quotient of a rank-five group. -/
abbrev RankFiveLineQuotient := Multiplicative (Fin 5 → ZMod 2)

local instance rankFiveLineKernelFintype : Fintype RankFiveLineKernel :=
  inferInstanceAs (Fintype (Fin 4 → ZMod 2))

/-- Add coordinate `j.succ` to coordinate zero. -/
def rankFiveLineTransvection (j : Fin 3) : MulAut RankFiveLineKernel :=
  let f (z : Fin 4 → ZMod 2) : Fin 4 → ZMod 2 := z + Pi.single 0 (z j.succ)
  have hzero (z : Fin 4 → ZMod 2) : f z 0 = z 0 + z j.succ := by
    change z 0 + (Pi.single (0 : Fin 4) (z j.succ) : Fin 4 → ZMod 2) 0 = _
    rw [Pi.single_eq_same]
  have hrest (z : Fin 4 → ZMod 2) (i : Fin 4) (hi : i ≠ 0) : f z i = z i := by
    change z i + (Pi.single (0 : Fin 4) (z j.succ) : Fin 4 → ZMod 2) i = _
    rw [Pi.single_eq_of_ne hi, add_zero]
  have hinv : Function.Involutive f := by
    intro z
    funext i
    by_cases hi : i = 0
    · subst i
      rw [hzero, hzero, hrest _ _ (Fin.succ_ne_zero _), add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · rw [hrest _ _ hi, hrest _ _ hi]
  (show (Fin 4 → ZMod 2) ≃+ (Fin 4 → ZMod 2) from
    { toFun := f
      invFun := f
      left_inv := hinv
      right_inv := hinv
      map_add' a b := by
        funext i
        by_cases hi : i = 0
        · subst i
          simp only [hzero, Pi.add_apply]
          ac_rfl
        · simp only [hrest _ _ hi, Pi.add_apply] }).toMultiplicative

/-- The kernel coordinate read by an active lift. -/
def rankFiveLineCoordinate (r : Fin 4) (i : Fin 5) (hi : i.val < r.val) : Fin 4 :=
  ⟨i.val + 1, by omega⟩

/-- The first `r` lifts act by the canonical transvections. -/
def rankFiveLineAction (r : Fin 4) (i : Fin 5) : MulAut RankFiveLineKernel :=
  if hi : i.val < r.val then rankFiveLineTransvection ⟨i.val, by omega⟩ else 1

/-- The additive formula for an active lift on the kernel. -/
theorem rankFiveLineAction_toAdd (r : Fin 4) (i : Fin 5) (hi : i.val < r.val)
    (z : RankFiveLineKernel) :
    (rankFiveLineAction r i z).toAdd =
      z.toAdd + Pi.single 0 (z.toAdd (rankFiveLineCoordinate r i hi)) := by
  rw [rankFiveLineAction, dite_eq_left hi]
  rfl

/-- A passive lift acts trivially. -/
theorem rankFiveLineAction_passive (r : Fin 4) (i : Fin 5) (hi : ¬ i.val < r.val) :
    rankFiveLineAction r i = 1 := by
  rw [rankFiveLineAction, dite_eq_right hi]

private theorem rankFiveLineAction_fixed_iff (r : Fin 4) (i : Fin 5) (hi : i.val < r.val)
    (z : RankFiveLineKernel) :
    rankFiveLineAction r i z = z ↔ z.toAdd (rankFiveLineCoordinate r i hi) = 0 := by
  constructor
  · intro h
    have hz := congrArg (fun w : RankFiveLineKernel => w.toAdd 0) h
    change (rankFiveLineAction r i z).toAdd 0 = z.toAdd 0 at hz
    rw [rankFiveLineAction_toAdd r i hi, Pi.add_apply, Pi.single_eq_same] at hz
    exact add_left_cancel (hz.trans (add_zero _).symm)
  · intro h
    apply Multiplicative.toAdd.injective
    rw [rankFiveLineAction_toAdd r i hi, h]
    simp

private theorem rankFiveBinarySquare {d : ℕ} (z : Multiplicative (Fin d → ZMod 2)) :
    z ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • z.toAdd) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

/-- A marked rank-five extension with the canonical line action. -/
def RankFiveLineActionChart (r : Fin 4) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension RankFiveLineKernel P RankFiveLineQuotient) (x : Fin 5 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧
      ∀ i, S.conjAct (x i) = rankFiveLineAction r i

private theorem rankFive_squares_in_kernel {E : Type*} [Group E]
    (S : GroupExtension RankFiveLineKernel E RankFiveLineQuotient) (x : E) :
    ∃ a : RankFiveLineKernel, x ^ 2 = S.inl a := by
  have hk : x ^ 2 ∈ S.rightHom.ker := by
    change S.rightHom (x ^ 2) = 1
    rw [map_pow, rankFiveBinarySquare]
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hk)
  exact ⟨a, ha.symm⟩

private theorem exists_rankFive_normalized_line_lifts {E : Type*} [Group E]
    (r : Fin 4) (S : GroupExtension RankFiveLineKernel E RankFiveLineQuotient)
    (x : Fin 5 → E) (hbij : Function.Bijective (elementaryExtensionWord S x))
    (hx : ∀ i, S.conjAct (x i) = rankFiveLineAction r i) :
    ∃ y : Fin 5 → E, Function.Bijective (elementaryExtensionWord S y) ∧
      (∀ i, S.conjAct (y i) = rankFiveLineAction r i) ∧
      ∀ i j : Fin 5, i.val < r.val → ¬ j.val < r.val →
        ∃ b : RankFiveLineKernel, b.toAdd 0 = 0 ∧
          y j * y i = S.inl b * (y i * y j) := by
  classical
  have hsw (j : Fin 5) : ∃ c : RankFiveLineKernel,
      ∀ i : Fin 5, i.val < r.val →
        ∃ b : RankFiveLineKernel, b.toAdd 0 = 0 ∧
          (S.inl c * x j) * x i = S.inl b * (x i * (S.inl c * x j)) := by
    choose b hb using fun i : Fin 5 => chart_swap S (x i) (x j)
    let c : RankFiveLineKernel := Multiplicative.ofAdd fun k : Fin 4 =>
      (b ⟨k.val - 1, by omega⟩).toAdd 0
    refine ⟨c, fun i hi => ⟨c * (rankFiveLineAction r i c)⁻¹ * b i, ?_, ?_⟩⟩
    · have hc : c.toAdd (rankFiveLineCoordinate r i hi) = (b i).toAdd 0 := by
        rfl
      change c.toAdd 0 + (-(rankFiveLineAction r i c).toAdd 0) + (b i).toAdd 0 = 0
      rw [rankFiveLineAction_toAdd r i hi, Pi.add_apply, Pi.single_eq_same, hc]
      abel
    · exact change_activeSwap S (x i) (x j) _ (hx i) (b i) c (hb i)
  choose c hc using hsw
  let y (i : Fin 5) := if i.val < r.val then x i else S.inl (c i) * x i
  have hy (i : Fin 5) : S.rightHom (y i) = S.rightHom (x i) := by
    by_cases hi : i.val < r.val <;> simp [y, hi, S.rightHom_inl]
  refine ⟨y, elementaryExtensionWord_bijective_congr S x y hy hbij, ?_, ?_⟩
  · intro i
    calc
      S.conjAct (y i) = S.conjAct (x i) := by
        simp only [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hy i]
      _ = rankFiveLineAction r i := hx i
  · intro i j hi hj
    simpa only [y, ite_eq_left hi, ite_eq_right hj] using hc j i hi

private def rankFiveCommonFixed (r : Fin 4) (a : RankFiveLineKernel) : Prop :=
  ∀ i : Fin 3, i.val < r.val → a.toAdd i.succ = 0

private def rankFiveSquareCode (r : Fin 4) (i : Fin 5) (a : RankFiveLineKernel) : Prop :=
  if hi : i.val < r.val then a.toAdd (rankFiveLineCoordinate r i hi) = 0
  else rankFiveCommonFixed r a

private def rankFiveSwapCode (r : Fin 4) (p : ElementarySwapPosition (Fin 5))
    (b : RankFiveLineKernel) : Prop :=
  if hi : p.val.1.val < r.val then
    if p.val.2.val < r.val then True
    else b.toAdd 0 = 0 ∧ b.toAdd (rankFiveLineCoordinate r p.val.1 hi) = 0
  else rankFiveCommonFixed r b

private instance (r : Fin 4) (a : RankFiveLineKernel) : Decidable (rankFiveCommonFixed r a) := by
  unfold rankFiveCommonFixed
  infer_instance

private instance (r : Fin 4) (i : Fin 5) (a : RankFiveLineKernel) :
    Decidable (rankFiveSquareCode r i a) := by
  unfold rankFiveSquareCode
  infer_instance

private instance (r : Fin 4) (p : ElementarySwapPosition (Fin 5)) (a : RankFiveLineKernel) :
    Decidable (rankFiveSwapCode r p a) := by
  unfold rankFiveSwapCode
  infer_instance

private theorem rankFive_common_fixed_of_action (r : Fin 4) (a : RankFiveLineKernel)
    (h : ∀ i : Fin 5, i.val < r.val → rankFiveLineAction r i a = a) :
    rankFiveCommonFixed r a := by
  intro i hi
  let j : Fin 5 := ⟨i.val, by omega⟩
  exact (rankFiveLineAction_fixed_iff r j hi a).mp (h j hi)

private theorem rankFive_line_data_budget (r : Fin 4) (hr : r = 2 ∨ r = 3) :
    ((∏ i : Fin 5, Nat.card {a : RankFiveLineKernel // rankFiveSquareCode r i a}) *
      ∏ p : ElementarySwapPosition (Fin 5), Nat.card {b : RankFiveLineKernel // rankFiveSwapCode r p b}) ≤
        if r = 2 then 2 ^ 34 else 2 ^ 36 := by
  simp only [Nat.card_eq_fintype_card]
  exact (by decide +kernel : ∀ k : Fin 4, k = 2 ∨ k = 3 →
    ((∏ i : Fin 5, Fintype.card {a : RankFiveLineKernel // rankFiveSquareCode k i a}) *
      ∏ p : ElementarySwapPosition (Fin 5), Fintype.card {b : RankFiveLineKernel // rankFiveSwapCode k p b}) ≤
        if k = 2 then 2 ^ 34 else 2 ^ 36) r hr

/-- The two-active and three-active rank-five charts use at most thirty-four
and thirty-six bits of extension data, respectively. -/
theorem gWith_rank_five_line_action_chart_le (r : Fin 4) (hr : r = 2 ∨ r = 3) (n : ℕ) :
    gWith (RankFiveLineActionChart r) n ≤ if r = 2 then 2 ^ 34 else 2 ^ 36 := by
  let A (i : Fin 5) : Set RankFiveLineKernel := {a | rankFiveSquareCode r i a}
  let B (p : ElementarySwapPosition (Fin 5)) : Set RankFiveLineKernel := {b | rankFiveSwapCode r p b}
  apply le_trans _ (rankFive_line_data_budget r hr)
  apply gWith_elementary_extension_chart_le (Q := RankFiveLineQuotient)
    (RankFiveLineActionChart r) n (rankFiveLineAction r) A B
  intro E _ hE
  obtain ⟨S, x, hbij, hx⟩ := hE
  obtain ⟨y, hbij', hy, hsw⟩ := exists_rankFive_normalized_line_lifts r S x hbij hx
  choose a ha using fun i : Fin 5 => rankFive_squares_in_kernel S (y i)
  have hpass (i : Fin 5) (hi : ¬ i.val < r.val) : S.conjAct (y i) = 1 :=
    (hy i).trans (rankFiveLineAction_passive r i hi)
  refine ⟨S, y, hbij', hy, fun i => ?_, fun p => ?_⟩
  · refine ⟨⟨a i, ?_⟩, ha i⟩
    change rankFiveSquareCode r i (a i)
    by_cases hi : i.val < r.val
    · rw [rankFiveSquareCode, dite_eq_left hi]
      apply (rankFiveLineAction_fixed_iff r i hi (a i)).mp
      rw [← hy i]
      exact fixed_square_of_active_lift S (y i) (a i) (ha i)
    · rw [rankFiveSquareCode, dite_eq_right hi]
      apply rankFive_common_fixed_of_action
      intro j hj
      obtain ⟨b, hb⟩ := chart_swap S (y j) (y i)
      have h := activePairRelation_of_lifts S (y j) (y i) _ (hy j)
        (hpass i hi) (a i) b (ha i) hb
      change rankFiveLineAction r j (a i) * (a i)⁻¹ * b ^ 2 = 1 at h
      rwa [rankFiveBinarySquare, mul_one, mul_inv_eq_one] at h
  · let i := p.val.1
    let j := p.val.2
    by_cases hi : i.val < r.val
    · by_cases hj : j.val < r.val
      · obtain ⟨b, hb⟩ := chart_swap S (y i) (y j)
        refine ⟨⟨b, ?_⟩, hb⟩
        change rankFiveSwapCode r p b
        change p.val.1.val < r.val at hi
        change p.val.2.val < r.val at hj
        simp only [rankFiveSwapCode, dite_eq_left hi, ite_eq_left hj]
      · obtain ⟨b, hb0, hb⟩ := hsw i j hi hj
        have hfix : S.conjAct (y j) (a i) = a i := by
          rw [hpass j hj, MulAut.one_apply]
        have hs := activeSwap_fixed_of_fixed_square S (y i) (y j) (a i) b (ha i) hfix hb
          (rankFiveBinarySquare b)
        rw [hy i] at hs
        refine ⟨⟨b, ?_⟩, hb⟩
        change rankFiveSwapCode r p b
        change p.val.1.val < r.val at hi
        change ¬ p.val.2.val < r.val at hj
        rw [rankFiveSwapCode, dite_eq_left hi, ite_eq_right hj]
        exact ⟨hb0, (rankFiveLineAction_fixed_iff r i hi b).mp hs⟩
    · have hj : ¬ j.val < r.val := by
        have hlt : i.val < j.val := p.property
        omega
      obtain ⟨b, hb⟩ := chart_swap S (y i) (y j)
      refine ⟨⟨b, ?_⟩, hb⟩
      change rankFiveSwapCode r p b
      rw [rankFiveSwapCode, dite_eq_right hi]
      apply rankFive_common_fixed_of_action
      intro k _
      rw [← hy k]
      exact fixed_swap_of_passive_lifts S (y k) (y i) (y j) (hpass i hi) (hpass j hj) b hb

end Erdos1160

/-- info: 'Erdos1160.gWith_rank_five_line_action_chart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_rank_five_line_action_chart_le
