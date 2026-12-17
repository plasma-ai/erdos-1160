module

public import Erdos1160.Order1024RankSixFourFourAction
import all Erdos1160.Order1024RankSixFourFourAction
import all Erdos1160.FourTimesFourFrattiniAction
import all Erdos1160.FourTimesFourRankFiveCyclicCharts
import all Erdos1160.FourTimesFourRankFiveChartCount
import all Erdos1160.FourTimesFourRankFiveCoupledCount
import all Erdos1160.NormalizedElementaryActiveExtension

/-!
# Counting rank-six actions over C4 × C4

Each passive square is counted with its first swap. A swap between
passive lifts lies in the subgroup of elements killed by squaring.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

local instance rankSixFourFourCountFintype : Fintype FourTimesFourKernel :=
  inferInstanceAs (Fintype (ZMod 4 × ZMod 4))
local instance rankSixFourFourCountDecidableEq : DecidableEq FourTimesFourKernel :=
  inferInstanceAs (DecidableEq (ZMod 4 × ZMod 4))

private def fourFourRankSixSquareAllowed (w : Fin 6 → Fin 16) (j : Fin 6) (a : FourTimesFourKernel) : Prop :=
  if w j = 0 then
    True
  else fourFourSquareRep (w j) a

private instance (w : Fin 6 → Fin 16) (j : Fin 6) (a : FourTimesFourKernel) :
    Decidable (fourFourRankSixSquareAllowed w j a) := by
  unfold fourFourRankSixSquareAllowed
  infer_instance

private def fourFourRankSixSwapAllowed (w : Fin 6 → Fin 16) (p : ElementarySwapPosition (Fin 6))
    (b : FourTimesFourKernel) : Prop :=
  if w p.val.1 = 0 then
    b ^ 2 = 1
  else if w p.val.2 = 0 then
    if p.val.1 = 0 then fourFourSwapRep (w p.val.1) b
    else b * fourTimesFourAut (w p.val.1) b = 1
  else
    (∃ a : FourTimesFourKernel, fourTimesFourAut (w p.val.1) a = a ∧
      fourTimesFourAut (w p.val.2) a = b * fourTimesFourAut (w p.val.1) b * a) ∧
    (∃ a : FourTimesFourKernel, fourTimesFourAut (w p.val.2) a = a ∧
      fourTimesFourAut (w p.val.1) a = b⁻¹ * fourTimesFourAut (w p.val.2) b⁻¹ * a)

private instance (w : Fin 6 → Fin 16) (p : ElementarySwapPosition (Fin 6)) (b : FourTimesFourKernel) :
    Decidable (fourFourRankSixSwapAllowed w p b) := by
  unfold fourFourRankSixSwapAllowed
  infer_instance

private def FourFourRankSixActionChart (w : Fin 6 → Fin 16) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension FourTimesFourKernel P FourFourRankSixQuotient) (x : Fin 6 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧
      ∀ j, S.conjAct (x j) = fourTimesFourAut (w j)

set_option maxHeartbeats 1500000 in
private theorem fourFour_rankSix_normalized_chart (w : Fin 6 → Fin 16) (hw : w 0 ≠ 0)
    (hp : ∀ (p : ElementarySwapPosition (Fin 6)), w p.val.1 = 0 → w p.val.2 = 0)
    (P : FiniteGrp.{0}) (h : FourFourRankSixActionChart w P) :
    ∃ (S : GroupExtension FourTimesFourKernel P FourFourRankSixQuotient) (x : Fin 6 → P),
      Function.Bijective (elementaryExtensionWord S x) ∧
      (∀ j, S.conjAct (x j) = fourTimesFourAut (w j)) ∧
      (∀ j, ∃ a : {v : FourTimesFourKernel // fourFourRankSixSquareAllowed w j v},
        x j ^ 2 = S.inl a) ∧
      ∀ p : ElementarySwapPosition (Fin 6),
        ∃ b : {v : FourTimesFourKernel // fourFourRankSixSwapAllowed w p v},
          x p.val.2 * x p.val.1 = S.inl b * (x p.val.1 * x p.val.2) := by
  classical
  obtain ⟨S, x, hbij, hact⟩ := h
  have htriv (c : FourTimesFourKernel) : S.conjAct (S.inl c) = 1 := by
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply,
      S.rightHom_inl, map_one]
  have hsq (j : Fin 6) : ∃ a : FourTimesFourKernel, x j ^ 2 = S.inl a :=
    fourFour_lift_square S fourFourRankSixQuotient_square (x j)
  choose a ha using hsq
  have hactive (j : Fin 6) : ∃ c : FourTimesFourKernel,
      fourFourSquareRep (w j) (c * fourTimesFourAut (w j) c * a j) := by
    have hf := fixed_square_of_active_lift S (x j) (a j) (ha j)
    rw [hact j] at hf
    exact fourFourSquareRep_exists (w j) (a j) hf
  choose c hc using hactive
  let t (j : Fin 6) := if w j = 0 then x j else S.inl (c j) * x j
  have ht (j : Fin 6) : S.conjAct (t j) = fourTimesFourAut (w j) := by
    by_cases hj : w j = 0
    · simp only [t, ite_eq_left hj, hact]
    · simp only [t, ite_eq_right hj, map_mul, htriv, one_mul, hact]
  have htsq (j : Fin 6) (hj : w j ≠ 0) :
      t j ^ 2 = S.inl (c j * fourTimesFourAut (w j) (c j) * a j) := by
    rw [show t j = S.inl (c j) * x j by simp [t, hj], fourFour_replaced_square S _ _ _ (ha j),
      hact j]
  have hs (j : Fin 6) (hj : w j = 0) : ∃ c : FourTimesFourKernel,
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
  let y (j : Fin 6) := if h : w j = 0 then S.inl (d j h) * t j else t j
  have hy (j : Fin 6) : S.conjAct (y j) = fourTimesFourAut (w j) := by
    by_cases hj : w j = 0
    · simp only [y, dite_eq_left hj, map_mul, htriv, one_mul, ht]
    · simp only [y, dite_eq_right hj, ht]
  have hty (j : Fin 6) (hj : w j ≠ 0) : y j = t j := by simp [y, hj]
  have hproj (j : Fin 6) : S.rightHom (y j) = S.rightHom (x j) := by
    by_cases hj : w j = 0 <;> simp [y, t, hj, S.rightHom_inl]
  have hysq (j : Fin 6) : ∃ a : FourTimesFourKernel, y j ^ 2 = S.inl a :=
    fourFour_lift_square S fourFourRankSixQuotient_square (y j)
  choose s hS using hysq
  refine ⟨S, y, elementaryExtensionWord_bijective_congr S x y hproj hbij, hy, fun j => ?_, fun p => ?_⟩
  · by_cases hj : w j = 0
    · refine ⟨⟨s j, ?_⟩, hS j⟩
      simp [fourFourRankSixSquareAllowed, hj]
    · refine ⟨⟨_, ?_⟩, (congrArg (fun v : P => v ^ 2) (hty j hj)).trans (htsq j hj)⟩
      rw [fourFourRankSixSquareAllowed, ite_eq_right hj]
      exact hc j
  · obtain ⟨b, hb⟩ := fourFour_lift_swap S (y p.val.1) (y p.val.2)
    let i := p.val.1
    let j := p.val.2
    by_cases hi : w i = 0
    · have hj := hp p hi
      have hi' : S.conjAct (y i) = 1 := (hy i).trans (hi.symm ▸ fourTimesFourAut_zero)
      have hj' : S.conjAct (y j) = 1 := (hy j).trans (hj.symm ▸ fourTimesFourAut_zero)
      refine ⟨⟨b, ?_⟩, hb⟩
      rw [fourFourRankSixSwapAllowed, ite_eq_left hi]
      have hn := activeSwap_mem_norm_ker S (y i) (y j) 1 hi' hj' (s i) b (hS i) hb
      change b * (1 : MulAut FourTimesFourKernel) b = 1 at hn
      rwa [MulAut.one_apply, ← pow_two] at hn
    · by_cases hj : w j = 0
      · by_cases hi₀ : i = 0
        · obtain ⟨b', hb'⟩ := hd j hj
          have hswap : y j * y i = S.inl b' * (y i * y j) := by
            rw [show y i = t 0 from hi₀.symm ▸ hty 0 hw]
            simpa only [y, dite_eq_left hj, dite_eq_right hw] using hb'
          refine ⟨⟨b', ?_⟩, hswap⟩
          rw [fourFourRankSixSwapAllowed, ite_eq_right hi, ite_eq_left hj, ite_eq_left hi₀]
          change fourFourSwapRep (w i) b'.val
          rw [hi₀]
          exact b'.property
        · have hj' : S.conjAct (y j) = 1 := (hy j).trans (hj.symm ▸ fourTimesFourAut_zero)
          refine ⟨⟨b, ?_⟩, hb⟩
          rw [fourFourRankSixSwapAllowed, ite_eq_right hi, ite_eq_left hj, ite_eq_right hi₀]
          exact activeSwap_mem_norm_ker S _ _ _ (hy i) hj' _ _ (hS i) hb
      · refine ⟨⟨b, ?_⟩, hb⟩
        rw [fourFourRankSixSwapAllowed, ite_eq_right hi, ite_eq_right hj]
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

private abbrev FourFourRankSixActive (w : Fin 6 → Fin 16) := {j : Fin 6 // w j ≠ 0}
private abbrev FourFourRankSixPassive (w : Fin 6 → Fin 16) := {j : Fin 6 // w j = 0}
private abbrev FourFourRankSixOtherSwap (w : Fin 6 → Fin 16) :=
  {p : ElementarySwapPosition (Fin 6) // p.val.1 ≠ 0 ∨ w p.val.2 ≠ 0}

private def fourFourRankSixFirstSwap (w : Fin 6 → Fin 16) (hw : w 0 ≠ 0) (j : FourFourRankSixPassive w) :
    ElementarySwapPosition (Fin 6) :=
  ⟨(0, j.val), by
    apply Fin.pos_iff_ne_zero.mpr
    intro hj
    change j.val = 0 at hj
    have h : w j.val = 0 := j.property
    rw [hj] at h
    exact hw h⟩

private def fourFourRankSixPassiveAllowed (w : Fin 6 → Fin 16) (hw : w 0 ≠ 0)
    (j : FourFourRankSixPassive w) (v : FourTimesFourKernel × FourTimesFourKernel) : Prop :=
  fourFourRankSixSquareAllowed w j.val v.1 ∧ fourFourRankSixSwapAllowed w (fourFourRankSixFirstSwap w hw j) v.2 ∧
    fourTimesFourAut (w 0) v.1 = v.2 ^ 2 * v.1

private instance (w : Fin 6 → Fin 16) (hw : w 0 ≠ 0) (j : FourFourRankSixPassive w)
    (v : FourTimesFourKernel × FourTimesFourKernel) :
    Decidable (fourFourRankSixPassiveAllowed w hw j v) := by
  unfold fourFourRankSixPassiveAllowed
  infer_instance

private abbrev FourFourRankSixActiveDatum (w : Fin 6 → Fin 16) (j : FourFourRankSixActive w) :=
  {a : FourTimesFourKernel // fourFourRankSixSquareAllowed w j.val a}

private abbrev FourFourRankSixPassiveDatum (w : Fin 6 → Fin 16) (hw : w 0 ≠ 0) (j : FourFourRankSixPassive w) :=
  {v : FourTimesFourKernel × FourTimesFourKernel // fourFourRankSixPassiveAllowed w hw j v}

private abbrev FourFourRankSixSwapDatum (w : Fin 6 → Fin 16) (p : FourFourRankSixOtherSwap w) :=
  {b : FourTimesFourKernel // fourFourRankSixSwapAllowed w p.val b}

private abbrev FourFourRankSixCoupledCode (w : Fin 6 → Fin 16) (hw : w 0 ≠ 0) :=
  ((j : FourFourRankSixActive w) → FourFourRankSixActiveDatum w j) ×
    ((j : FourFourRankSixPassive w) → FourFourRankSixPassiveDatum w hw j) ×
    ((p : FourFourRankSixOtherSwap w) → FourFourRankSixSwapDatum w p)

private def fourFourRankSixCoupledBound (w : Fin 6 → Fin 16) (hw : w 0 ≠ 0) : ℕ :=
  (∏ j : FourFourRankSixActive w, Fintype.card (FourFourRankSixActiveDatum w j)) *
    ((∏ j : FourFourRankSixPassive w, Fintype.card (FourFourRankSixPassiveDatum w hw j)) *
      (∏ p : FourFourRankSixOtherSwap w, Fintype.card (FourFourRankSixSwapDatum w p)))

set_option maxHeartbeats 1500000 in
private theorem gWith_fourFour_rankSix_coupled_chart_le (w : Fin 6 → Fin 16) (hw : w 0 ≠ 0)
    (hp : ∀ (p : ElementarySwapPosition (Fin 6)), w p.val.1 = 0 → w p.val.2 = 0) :
    gWith (FourFourRankSixActionChart w) 1024 ≤ fourFourRankSixCoupledBound w hw := by
  classical
  let C := classesWith (FourFourRankSixActionChart w) 1024
  let : Finite C := (classesWith_finite _ _).to_subtype
  have hrep (c : C) : ∃ P : FiniteGrp.{0},
      FourFourRankSixActionChart w P ∧ cls P = c.val := by
    obtain ⟨P, ⟨_, h⟩, hcls⟩ := c.property
    exact ⟨P, h, hcls⟩
  choose P hP hcls using hrep
  choose S x hbij hact hsq hswap using
    fun c => fourFour_rankSix_normalized_chart w hw hp (P c) (hP c)
  choose a ha using hsq
  choose b hb using hswap
  let Code := FourFourRankSixCoupledCode w hw
  have hcoupled (c : C) (j : FourFourRankSixPassive w) :
      fourTimesFourAut (w 0) (a c j.val).val =
        (b c (fourFourRankSixFirstSwap w hw j)).val ^ 2 * (a c j.val).val := by
    let p := fourFourRankSixFirstSwap w hw j
    let v := (b c p).val
    have hB : x c j.val * x c 0 = (S c).inl v * (x c 0 * x c j.val) := hb c p
    have hrev : x c 0 * x c j.val = (S c).inl v⁻¹ * (x c j.val * x c 0) := by
      rw [hB, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
    have hn := frattini_extension_swap_norm (S c) (x c j.val) (x c 0)
      (a c j.val).val v⁻¹ (ha c j.val) hrev
    rw [hact c 0, hact c j.val, j.property, fourTimesFourAut_zero, MulAut.one_apply,
      fourFour_inv_mul_inv] at hn
    exact hn
  let code (c : C) : Code :=
    (fun j => a c j.val,
      fun j => ⟨((a c j.val).val, (b c (fourFourRankSixFirstSwap w hw j)).val),
        (a c j.val).property, (b c (fourFourRankSixFirstSwap w hw j)).property, hcoupled c j⟩,
      fun p => b c p.val)
  have hinj : Function.Injective code := by
    intro c c' h
    have ha' (j : Fin 6) : (a c j).val = (a c' j).val := by
      by_cases hj : w j = 0
      · exact congrArg (fun z : Code => (z.2.1 ⟨j, hj⟩).val.1) h
      · exact congrArg (fun z : Code => (z.1 ⟨j, hj⟩).val) h
    have hb' (p : ElementarySwapPosition (Fin 6)) : (b c p).val = (b c' p).val := by
      by_cases hp' : p.val.1 ≠ 0 ∨ w p.val.2 ≠ 0
      · exact congrArg (fun z : Code => (z.2.2 ⟨p, hp'⟩).val) h
      · push Not at hp'
        obtain ⟨hi, hj⟩ := hp'
        let j : FourFourRankSixPassive w := ⟨p.val.2, hj⟩
        have heq : p = fourFourRankSixFirstSwap w hw j := Subtype.ext (Prod.ext hi rfl)
        rw [heq]
        exact congrArg (fun z : Code => (z.2.1 j).val.2) h
    have he := mulEquiv_of_same_elementary_lifts (S c) (S c') (x c) (x c')
      (fun j => (hact c j).trans (hact c' j).symm)
      (fun j => ⟨(a c j).val, ha c j, by simpa only [ha' j] using ha c' j⟩)
      (fun i j hij => by
        let p : ElementarySwapPosition (Fin 6) := ⟨(i, j), hij⟩
        exact ⟨(b c p).val, hb c p, by simpa only [hb' p] using hb c' p⟩)
      (hbij c) (hbij c')
    exact Subtype.ext ((hcls c).symm.trans (((cls_eq_iff _ _).2 he).trans (hcls c')))
  have hsize : Nat.card Code = fourFourRankSixCoupledBound w hw := by
    change Nat.card (FourFourRankSixCoupledCode w hw) = _
    rw [Nat.card_prod, Nat.card_prod, Nat.card_pi, Nat.card_pi, Nat.card_pi]
    simp only [fourFourRankSixCoupledBound, Nat.card_eq_fintype_card]
  exact (Nat.card_coe_set_eq C).symm.trans_le
    ((Nat.card_le_card_of_injective code hinj).trans_eq hsize)

end Erdos1160
