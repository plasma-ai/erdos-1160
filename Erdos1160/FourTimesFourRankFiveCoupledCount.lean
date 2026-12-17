module

public import Erdos1160.FourTimesFourRankFiveChartCount
import all Erdos1160.FourTimesFourFrattiniAction
import all Erdos1160.FourTimesFourRankFiveCyclicCharts
import all Erdos1160.FourTimesFourRankFiveChartCount
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Counting a passive square with its first swap

The norm equation determines the parity of the first swap from the
passive square. Keeping both coefficients in one code records this
constraint before multiplying the chart sizes.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset

namespace Erdos1160

local instance fourTimesFourCoupledFintype : Fintype FourTimesFourKernel :=
  inferInstanceAs (Fintype (ZMod 4 × ZMod 4))
local instance fourTimesFourCoupledDecidableEq : DecidableEq FourTimesFourKernel :=
  inferInstanceAs (DecidableEq (ZMod 4 × ZMod 4))

private abbrev FourFourActive (w : Fin 5 → Fin 16) := {j : Fin 5 // w j ≠ 0}
private abbrev FourFourPassive (w : Fin 5 → Fin 16) := {j : Fin 5 // w j = 0}
private abbrev FourFourOtherSwap (w : Fin 5 → Fin 16) :=
  {p : ElementarySwapPosition (Fin 5) // p.val.1 ≠ 0 ∨ w p.val.2 ≠ 0}

private def fourFourFirstSwap (w : Fin 5 → Fin 16) (hw : w 0 ≠ 0) (j : FourFourPassive w) :
    ElementarySwapPosition (Fin 5) :=
  ⟨(0, j.val), by
    apply Fin.pos_iff_ne_zero.mpr
    intro hj
    change j.val = 0 at hj
    have h : w j.val = 0 := j.property
    rw [hj] at h
    exact hw h⟩

private def fourFourPassiveAllowed (w : Fin 5 → Fin 16) (hw : w 0 ≠ 0)
    (j : FourFourPassive w) (v : FourTimesFourKernel × FourTimesFourKernel) : Prop :=
  fourFourSquareAllowed w j.val v.1 ∧ fourFourSwapAllowed w (fourFourFirstSwap w hw j) v.2 ∧
    fourTimesFourAut (w 0) v.1 = v.2 ^ 2 * v.1

private instance (w : Fin 5 → Fin 16) (hw : w 0 ≠ 0) (j : FourFourPassive w)
    (v : FourTimesFourKernel × FourTimesFourKernel) :
    Decidable (fourFourPassiveAllowed w hw j v) := by
  unfold fourFourPassiveAllowed
  infer_instance

private abbrev FourFourActiveDatum (w : Fin 5 → Fin 16) (j : FourFourActive w) :=
  {a : FourTimesFourKernel // fourFourSquareAllowed w j.val a}

private abbrev FourFourPassiveDatum (w : Fin 5 → Fin 16) (hw : w 0 ≠ 0) (j : FourFourPassive w) :=
  {v : FourTimesFourKernel × FourTimesFourKernel // fourFourPassiveAllowed w hw j v}

private abbrev FourFourSwapDatum (w : Fin 5 → Fin 16) (p : FourFourOtherSwap w) :=
  {b : FourTimesFourKernel // fourFourSwapAllowed w p.val b}

private abbrev FourFourCoupledCode (w : Fin 5 → Fin 16) (hw : w 0 ≠ 0) :=
  ((j : FourFourActive w) → FourFourActiveDatum w j) ×
    ((j : FourFourPassive w) → FourFourPassiveDatum w hw j) ×
    ((p : FourFourOtherSwap w) → FourFourSwapDatum w p)

private def fourFourCoupledBound (w : Fin 5 → Fin 16) (hw : w 0 ≠ 0) : ℕ :=
  (∏ j : FourFourActive w, Fintype.card (FourFourActiveDatum w j)) *
    ((∏ j : FourFourPassive w, Fintype.card (FourFourPassiveDatum w hw j)) *
      (∏ p : FourFourOtherSwap w, Fintype.card (FourFourSwapDatum w p)))

private theorem fourFour_inv_mul_inv :
    ∀ b : FourTimesFourKernel, b⁻¹ * b⁻¹ = b ^ 2 := by decide +kernel

set_option maxHeartbeats 1100000 in
private theorem gWith_fourFour_rankFive_coupled_chart_le (w : Fin 5 → Fin 16) (hw : w 0 ≠ 0)
    (hp : ∀ (p : ElementarySwapPosition (Fin 5)), w p.val.1 = 0 → w p.val.2 = 0) :
    gWith (FourFourRankFiveActionChart w) 512 ≤ fourFourCoupledBound w hw := by
  classical
  let C := classesWith (FourFourRankFiveActionChart w) 512
  let : Finite C := (classesWith_finite _ _).to_subtype
  have hrep (c : C) : ∃ P : FiniteGrp.{0},
      FourFourRankFiveActionChart w P ∧ cls P = c.val := by
    obtain ⟨P, ⟨_, h⟩, hcls⟩ := c.property
    exact ⟨P, h, hcls⟩
  choose P hP hcls using hrep
  choose S x hbij hact hsq hswap using
    fun c => fourFour_rankFive_normalized_chart w hw hp (P c) (hP c)
  choose a ha using hsq
  choose b hb using hswap
  let Code := FourFourCoupledCode w hw
  have hcoupled (c : C) (j : FourFourPassive w) :
      fourTimesFourAut (w 0) (a c j.val).val =
        (b c (fourFourFirstSwap w hw j)).val ^ 2 * (a c j.val).val := by
    let p := fourFourFirstSwap w hw j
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
      fun j => ⟨((a c j.val).val, (b c (fourFourFirstSwap w hw j)).val),
        (a c j.val).property, (b c (fourFourFirstSwap w hw j)).property, hcoupled c j⟩,
      fun p => b c p.val)
  have hinj : Function.Injective code := by
    intro c c' h
    have ha' (j : Fin 5) : (a c j).val = (a c' j).val := by
      by_cases hj : w j = 0
      · exact congrArg (fun z : Code => (z.2.1 ⟨j, hj⟩).val.1) h
      · exact congrArg (fun z : Code => (z.1 ⟨j, hj⟩).val) h
    have hb' (p : ElementarySwapPosition (Fin 5)) : (b c p).val = (b c' p).val := by
      by_cases hp' : p.val.1 ≠ 0 ∨ w p.val.2 ≠ 0
      · exact congrArg (fun z : Code => (z.2.2 ⟨p, hp'⟩).val) h
      · push Not at hp'
        obtain ⟨hi, hj⟩ := hp'
        let j : FourFourPassive w := ⟨p.val.2, hj⟩
        have heq : p = fourFourFirstSwap w hw j := Subtype.ext (Prod.ext hi rfl)
        rw [heq]
        exact congrArg (fun z : Code => (z.2.1 j).val.2) h
    have he := mulEquiv_of_same_elementary_lifts (S c) (S c') (x c) (x c')
      (fun j => (hact c j).trans (hact c' j).symm)
      (fun j => ⟨(a c j).val, ha c j, by simpa only [ha' j] using ha c' j⟩)
      (fun i j hij => by
        let p : ElementarySwapPosition (Fin 5) := ⟨(i, j), hij⟩
        exact ⟨(b c p).val, hb c p, by simpa only [hb' p] using hb c' p⟩)
      (hbij c) (hbij c')
    exact Subtype.ext ((hcls c).symm.trans (((cls_eq_iff _ _).2 he).trans (hcls c')))
  have hsize : Nat.card Code = fourFourCoupledBound w hw := by
    change Nat.card (FourFourCoupledCode w hw) = _
    rw [Nat.card_prod, Nat.card_prod, Nat.card_pi, Nat.card_pi, Nat.card_pi]
    simp only [fourFourCoupledBound, Nat.card_eq_fintype_card]
  exact (Nat.card_coe_set_eq C).symm.trans_le
    ((Nat.card_le_card_of_injective code hinj).trans_eq hsize)

private theorem fourFourSingleAction_prefix (i : Fin 16) (p : ElementarySwapPosition (Fin 5)) :
    fourFourSingleAction i p.val.1 = 0 → fourFourSingleAction i p.val.2 = 0 := by
  intro _
  have hj : p.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
  simp [fourFourSingleAction, hj]

private theorem fourFourSingleAction_one_le :
    gWith (FourFourRankFiveActionChart (fourFourSingleAction 1)) 512 ≤ 2 ^ 40 :=
  (gWith_fourFour_rankFive_coupled_chart_le (fourFourSingleAction 1) (by decide +kernel)
    (fourFourSingleAction_prefix 1)).trans (by decide +kernel)

private theorem fourFourSingleAction_nine_le :
    gWith (FourFourRankFiveActionChart (fourFourSingleAction 9)) 512 ≤ 2 ^ 30 :=
  (gWith_fourFour_rankFive_coupled_chart_le (fourFourSingleAction 9) (by decide +kernel)
    (fourFourSingleAction_prefix 9)).trans (by decide +kernel)

end Erdos1160
