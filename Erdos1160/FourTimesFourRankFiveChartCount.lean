module

public import Erdos1160.FourTimesFourRankFiveCyclicCharts
import Erdos1160.ElementaryExtensionChartCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.FourTimesFourFrattiniAction
import all Erdos1160.FourTimesFourRankFiveCyclicCharts
import all Erdos1160.NormalizedElementaryActiveExtension

/-!
# Counting marked extensions over C4 × C4

Normalize active squares by their norm images and the first swap against
each passive lift by its deviation image. The square norm equations bound
the remaining coefficients.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset Subgroup

namespace Erdos1160

local instance fourTimesFourChartFintype : Fintype FourTimesFourKernel :=
  inferInstanceAs (Fintype (ZMod 4 × ZMod 4))
local instance fourTimesFourChartDecidableEq : DecidableEq FourTimesFourKernel :=
  inferInstanceAs (DecidableEq (ZMod 4 × ZMod 4))

private def fourFourValue (a : FourTimesFourKernel) : ℕ := a.toAdd.1.val + 4 * a.toAdd.2.val

private def fourFourSquareRep (i : Fin 16) (a : FourTimesFourKernel) : Prop :=
  fourTimesFourAut i a = a ∧
    ∀ c : FourTimesFourKernel, fourFourValue a ≤ fourFourValue (c * fourTimesFourAut i c * a)

private instance (i : Fin 16) (a : FourTimesFourKernel) : Decidable (fourFourSquareRep i a) := by
  unfold fourFourSquareRep
  infer_instance

private def fourFourSwapRep (i : Fin 16) (b : FourTimesFourKernel) : Prop :=
  b * fourTimesFourAut i b = 1 ∧
    ∀ c : FourTimesFourKernel, fourFourValue b ≤ fourFourValue (c * (fourTimesFourAut i c)⁻¹ * b)

private instance (i : Fin 16) (b : FourTimesFourKernel) : Decidable (fourFourSwapRep i b) := by
  unfold fourFourSwapRep
  infer_instance

private theorem fourFourSquareRep_exists :
    ∀ (i : Fin 16) (a : FourTimesFourKernel), fourTimesFourAut i a = a →
      ∃ c : FourTimesFourKernel, fourFourSquareRep i (c * fourTimesFourAut i c * a) := by
  decide +kernel

private theorem fourFourSwapRep_exists :
    ∀ (i : Fin 16) (b : FourTimesFourKernel), b * fourTimesFourAut i b = 1 →
      ∃ c : FourTimesFourKernel, fourFourSwapRep i (c * (fourTimesFourAut i c)⁻¹ * b) := by
  decide +kernel

private def fourFourSquareAllowed (w : Fin 5 → Fin 16) (j : Fin 5) (a : FourTimesFourKernel) : Prop :=
  if w j = 0 then
    ∀ k : Fin 5, ∃ b : FourTimesFourKernel, b * fourTimesFourAut (w k) b = 1 ∧
      fourTimesFourAut (w k) a = b ^ 2 * a
  else fourFourSquareRep (w j) a

private instance (w : Fin 5 → Fin 16) (j : Fin 5) (a : FourTimesFourKernel) :
    Decidable (fourFourSquareAllowed w j a) := by
  unfold fourFourSquareAllowed
  infer_instance

private def fourFourSwapAllowed (w : Fin 5 → Fin 16) (p : ElementarySwapPosition (Fin 5))
    (b : FourTimesFourKernel) : Prop :=
  if w p.val.1 = 0 then
    ∀ j : Fin 5, fourTimesFourAut (w j) b = b
  else if w p.val.2 = 0 then
    if p.val.1 = 0 then fourFourSwapRep (w p.val.1) b
    else b * fourTimesFourAut (w p.val.1) b = 1
  else
    (∃ a : FourTimesFourKernel, fourTimesFourAut (w p.val.1) a = a ∧
      fourTimesFourAut (w p.val.2) a = b * fourTimesFourAut (w p.val.1) b * a) ∧
    (∃ a : FourTimesFourKernel, fourTimesFourAut (w p.val.2) a = a ∧
      fourTimesFourAut (w p.val.1) a = b⁻¹ * fourTimesFourAut (w p.val.2) b⁻¹ * a)

private instance (w : Fin 5 → Fin 16) (p : ElementarySwapPosition (Fin 5)) (b : FourTimesFourKernel) :
    Decidable (fourFourSwapAllowed w p b) := by
  unfold fourFourSwapAllowed
  infer_instance

private def fourFourChartBound (w : Fin 5 → Fin 16) : ℕ :=
  (∏ j : Fin 5, Fintype.card {a : FourTimesFourKernel // fourFourSquareAllowed w j a}) *
    (∏ p : ElementarySwapPosition (Fin 5),
      Fintype.card {b : FourTimesFourKernel // fourFourSwapAllowed w p b})

private def FourFourRankFiveActionChart (w : Fin 5 → Fin 16) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension FourTimesFourKernel P FourFourRankFiveQuotient) (x : Fin 5 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧
      ∀ j, S.conjAct (x j) = fourTimesFourAut (w j)

private theorem fourFour_replaced_square {E Q : Type*} [Group E] [Group Q]
    (S : GroupExtension FourTimesFourKernel E Q) (x : E) (a c : FourTimesFourKernel)
    (ha : x ^ 2 = S.inl a) :
    (S.inl c * x) ^ 2 = S.inl (c * S.conjAct x c * a) := by
  have hm : S.inl (S.conjAct x c) * x = x * S.inl c := by
    rw [S.inl_conjAct_comm]
    group
  calc
    _ = S.inl c * ((x * S.inl c) * x) := by rw [pow_two]; group
    _ = S.inl c * ((S.inl (S.conjAct x c) * x) * x) := by rw [hm]
    _ = _ := by rw [mul_assoc, ← pow_two, ha, map_mul, map_mul, mul_assoc]

set_option maxHeartbeats 1500000 in
private theorem fourFour_rankFive_normalized_chart (w : Fin 5 → Fin 16) (hw : w 0 ≠ 0)
    (hp : ∀ (p : ElementarySwapPosition (Fin 5)), w p.val.1 = 0 → w p.val.2 = 0)
    (P : FiniteGrp.{0}) (h : FourFourRankFiveActionChart w P) :
    ∃ (S : GroupExtension FourTimesFourKernel P FourFourRankFiveQuotient) (x : Fin 5 → P),
      Function.Bijective (elementaryExtensionWord S x) ∧
      (∀ j, S.conjAct (x j) = fourTimesFourAut (w j)) ∧
      (∀ j, ∃ a : {v : FourTimesFourKernel // fourFourSquareAllowed w j v},
        x j ^ 2 = S.inl a) ∧
      ∀ p : ElementarySwapPosition (Fin 5),
        ∃ b : {v : FourTimesFourKernel // fourFourSwapAllowed w p v},
          x p.val.2 * x p.val.1 = S.inl b * (x p.val.1 * x p.val.2) := by
  classical
  obtain ⟨S, x, hbij, hact⟩ := h
  have htriv (c : FourTimesFourKernel) : S.conjAct (S.inl c) = 1 := by
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply,
      S.rightHom_inl, map_one]
  have hsq (j : Fin 5) : ∃ a : FourTimesFourKernel, x j ^ 2 = S.inl a :=
    fourFour_lift_square S fourFourRankFiveQuotient_square (x j)
  choose a ha using hsq
  have hactive (j : Fin 5) : ∃ c : FourTimesFourKernel,
      fourFourSquareRep (w j) (c * fourTimesFourAut (w j) c * a j) := by
    have hf := fixed_square_of_active_lift S (x j) (a j) (ha j)
    rw [hact j] at hf
    exact fourFourSquareRep_exists (w j) (a j) hf
  choose c hc using hactive
  let t (j : Fin 5) := if w j = 0 then x j else S.inl (c j) * x j
  have ht (j : Fin 5) : S.conjAct (t j) = fourTimesFourAut (w j) := by
    by_cases hj : w j = 0
    · simp only [t, ite_eq_left hj, hact]
    · simp only [t, ite_eq_right hj, map_mul, htriv, one_mul, hact]
  have htsq (j : Fin 5) (hj : w j ≠ 0) :
      t j ^ 2 = S.inl (c j * fourTimesFourAut (w j) (c j) * a j) := by
    rw [show t j = S.inl (c j) * x j by simp [t, hj], fourFour_replaced_square S _ _ _ (ha j),
      hact j]
  have hs (j : Fin 5) (hj : w j = 0) : ∃ c : FourTimesFourKernel,
      ∃ b : {v : FourTimesFourKernel // fourFourSwapRep (w 0) v},
      (S.inl c * t j) * t 0 = S.inl b * (t 0 * (S.inl c * t j)) := by
    obtain ⟨b, hb⟩ := fourFour_lift_swap S (t 0) (t j)
    have htj := ht j
    rw [hj, fourTimesFourAut_zero] at htj
    have hn : b * fourTimesFourAut (w 0) b = 1 :=
      activeSwap_mem_norm_ker S _ _ _ (ht 0) htj _ _ (htsq 0 hw) hb
    obtain ⟨d, hd⟩ := fourFourSwapRep_exists (w 0) b hn
    exact ⟨d, ⟨_, hd⟩, change_activeSwap S _ _ _ (ht 0) b d hb⟩
  choose d hd using hs
  let y (j : Fin 5) := if h : w j = 0 then S.inl (d j h) * t j else t j
  have hy (j : Fin 5) : S.conjAct (y j) = fourTimesFourAut (w j) := by
    by_cases hj : w j = 0
    · simp only [y, dite_eq_left hj, map_mul, htriv, one_mul, ht]
    · simp only [y, dite_eq_right hj, ht]
  have hty (j : Fin 5) (hj : w j ≠ 0) : y j = t j := by simp [y, hj]
  have hproj (j : Fin 5) : S.rightHom (y j) = S.rightHom (x j) := by
    by_cases hj : w j = 0 <;> simp [y, t, hj, S.rightHom_inl]
  have hysq (j : Fin 5) : ∃ a : FourTimesFourKernel, y j ^ 2 = S.inl a :=
    fourFour_lift_square S fourFourRankFiveQuotient_square (y j)
  choose s hS using hysq
  refine ⟨S, y, elementaryExtensionWord_bijective_congr S x y hproj hbij, hy, fun j => ?_, fun p => ?_⟩
  · by_cases hj : w j = 0
    · refine ⟨⟨s j, ?_⟩, hS j⟩
      rw [fourFourSquareAllowed, ite_eq_left hj]
      intro k
      have htr := (hy j).trans (hj.symm ▸ fourTimesFourAut_zero)
      have hn := fourFour_passive_square_norm S fourFourRankFiveQuotient_square
        (y k) (y j) htr (s j) (hS j)
      rwa [hy k] at hn
    · refine ⟨⟨_, ?_⟩, (congrArg (fun v : P => v ^ 2) (hty j hj)).trans (htsq j hj)⟩
      rw [fourFourSquareAllowed, ite_eq_right hj]
      exact hc j
  · obtain ⟨b, hb⟩ := fourFour_lift_swap S (y p.val.1) (y p.val.2)
    let i := p.val.1
    let j := p.val.2
    by_cases hi : w i = 0
    · have hj := hp p hi
      have hi' : S.conjAct (y i) = 1 := (hy i).trans (hi.symm ▸ fourTimesFourAut_zero)
      have hj' : S.conjAct (y j) = 1 := (hy j).trans (hj.symm ▸ fourTimesFourAut_zero)
      refine ⟨⟨b, ?_⟩, hb⟩
      rw [fourFourSwapAllowed, ite_eq_left hi]
      intro k
      have hf := fixed_swap_of_passive_lifts S (y k) (y i) (y j) hi' hj' b hb
      rwa [hy k] at hf
    · by_cases hj : w j = 0
      · by_cases hi₀ : i = 0
        · obtain ⟨b', hb'⟩ := hd j hj
          have hswap : y j * y i = S.inl b' * (y i * y j) := by
            rw [show y i = t 0 from hi₀.symm ▸ hty 0 hw]
            simpa only [y, dite_eq_left hj, dite_eq_right hw] using hb'
          refine ⟨⟨b', ?_⟩, hswap⟩
          rw [fourFourSwapAllowed, ite_eq_right hi, ite_eq_left hj, ite_eq_left hi₀]
          change fourFourSwapRep (w i) b'.val
          rw [hi₀]
          exact b'.property
        · have hj' : S.conjAct (y j) = 1 := (hy j).trans (hj.symm ▸ fourTimesFourAut_zero)
          refine ⟨⟨b, ?_⟩, hb⟩
          rw [fourFourSwapAllowed, ite_eq_right hi, ite_eq_left hj, ite_eq_right hi₀]
          exact activeSwap_mem_norm_ker S _ _ _ (hy i) hj' _ _ (hS i) hb
      · refine ⟨⟨b, ?_⟩, hb⟩
        rw [fourFourSwapAllowed, ite_eq_right hi, ite_eq_right hj]
        have hs_i := fixed_square_of_active_lift S (y i) (s i) (hS i)
        have hs_j := fixed_square_of_active_lift S (y j) (s j) (hS j)
        have hbback : y i * y j = S.inl b⁻¹ * (y j * y i) := by
          rw [show y j * y i = S.inl b * (y i * y j) from hb, ← mul_assoc,
            ← map_mul, inv_mul_cancel, map_one, one_mul]
        have hni := frattini_extension_swap_norm S _ _ _ _ (hS i) hb
        have hnj := frattini_extension_swap_norm S _ _ _ _ (hS j) hbback
        rw [hy i] at hs_i
        rw [hy j] at hs_j
        rw [hy j, hy i] at hni
        rw [hy j, hy i] at hnj
        exact ⟨⟨s i, hs_i, hni⟩, ⟨s j, hs_j, hnj⟩⟩

private theorem gWith_fourFour_rankFive_action_chart_le (w : Fin 5 → Fin 16) (hw : w 0 ≠ 0)
    (hp : ∀ (p : ElementarySwapPosition (Fin 5)), w p.val.1 = 0 → w p.val.2 = 0) :
    gWith (FourFourRankFiveActionChart w) 512 ≤ fourFourChartBound w := by
  let A (j : Fin 5) : Set FourTimesFourKernel := {a | fourFourSquareAllowed w j a}
  let B (p : ElementarySwapPosition (Fin 5)) : Set FourTimesFourKernel := {b | fourFourSwapAllowed w p b}
  have hc := gWith_elementary_extension_chart_le (FourFourRankFiveActionChart w)
    512 (fun j => fourTimesFourAut (w j)) A B (fun P _ => fourFour_rankFive_normalized_chart w hw hp P)
  have hA (j : Fin 5) : Nat.card (A j) =
      Fintype.card {a : FourTimesFourKernel // fourFourSquareAllowed w j a} := Nat.card_eq_fintype_card
  have hB (p : ElementarySwapPosition (Fin 5)) : Nat.card (B p) =
      Fintype.card {b : FourTimesFourKernel // fourFourSwapAllowed w p b} := Nat.card_eq_fintype_card
  simpa only [fourFourChartBound, hA, hB] using hc

private def fourFourSingleAction (i : Fin 16) (j : Fin 5) : Fin 16 := if j = 0 then i else 0

private def fourFourCyclicBudget (i : Fin 16) : ℕ :=
  if fourFourCyclicIndex i then if i = 9 then 2 ^ 38 else 2 ^ 44 else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem fourFourCyclicBound_certificate :
    ∀ i : Fin 16, fourFourCyclicIndex i →
      fourFourChartBound (fourFourSingleAction i) ≤ fourFourCyclicBudget i := by
  decide +kernel

/-- The rank-five order-512 C4 × C4 Frattini branch with cyclic nontrivial action. -/
theorem order512_rank_five_four_four_frattini_index_two_le :
    gWith RankFiveFourFourFrattiniIndexTwo 512 ≤ 105827994173440 := by
  let F (i : Fin 16) (P : FiniteGrp.{0}) :=
    fourFourCyclicIndex i ∧ FourFourRankFiveActionChart (fourFourSingleAction i) P
  refine (Higman.gWith_le_sum_of_order_cover F (n := 512) ?_).trans ?_
  · intro P hP hr
    obtain ⟨i, S, x, hi, hbij, ha, hp⟩ := rank_five_four_four_cyclic_chart_cover P hP hr
    refine ⟨i, hi, S, x, hbij, fun j => ?_⟩
    by_cases hj : j = 0
    · subst j
      exact ha
    · simpa only [fourFourSingleAction, ite_eq_right hj, fourTimesFourAut_zero] using hp j hj
  · have hk (i : Fin 16) : gWith (F i) 512 ≤ fourFourCyclicBudget i := by
      by_cases hi : fourFourCyclicIndex i
      · have hi₀ : i ≠ 0 := by
          intro h
          subst i
          exact (by decide +kernel : ¬ fourFourCyclicIndex 0) hi
        have hpre (p : ElementarySwapPosition (Fin 5)) :
            fourFourSingleAction i p.val.1 = 0 → fourFourSingleAction i p.val.2 = 0 := by
          intro _
          have hj : p.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
          simp [fourFourSingleAction, hj]
        have hh := gWith_fourFour_rankFive_action_chart_le (fourFourSingleAction i)
          (by simpa [fourFourSingleAction] using hi₀) hpre
        have hcover : gWith (F i) 512 ≤ gWith (FourFourRankFiveActionChart (fourFourSingleAction i)) 512 :=
          Higman.gWith_le_of_order_cover (fun _ _ h => h.2)
        exact hcover.trans (hh.trans (fourFourCyclicBound_certificate i hi))
      · have hnone : classesWith (F i) 512 = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          rintro _ ⟨P, ⟨_, hP⟩, _⟩
          exact hi hP.1
        change (classesWith (F i) 512).ncard ≤ _
        rw [hnone, Set.ncard_empty]
        exact Nat.zero_le _
    exact (Finset.sum_le_sum fun i _ => hk i).trans (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.order512_rank_five_four_four_frattini_index_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_rank_five_four_four_frattini_index_two_le
