module

public import Erdos1160.EdgeOddCentralizerCensus
public import Erdos1160.SolvableChiefFactorCubicBound
import all Erdos1160.EdgeOddCentralizerCensus
import all Erdos1160.GroupExtensionQuotientCount
import Erdos1160.RestrictedKernelCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.GroupExtensionCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Counting solvable centralizer images of bounded order -/

@[expose] public section

open Finset

namespace Erdos1160

def HasSmallCentralizerCell (C : FiniteGrp.{0} → Prop) (w n d R : ℕ) (D : FiniteGrp.{0}) : Prop :=
  ∃ W : FiniteGrp.{0}, Nat.card W = w ∧ (C W ∧ Odd (Nat.card (Subgroup.center W))) ∧
    HasOddCentralizerOver W n d R D

abbrev HasSmallSolvableCentralizerCell := HasSmallCentralizerCell (fun W => Group.IsSolvable W)

private theorem small_centralizer_cell_le {C : FiniteGrp.{0} → Prop} {w n d R s : ℕ}
    (hn : 0 < n) (hs : oddPart n ≤ 2^s) (hw : w ≤ 2^s) (hwn : w ∣ n)
    (hC : gWith C w ≤ 2^(s^3+2*s)) :
    gWith (HasSmallCentralizerCell C w n d R) n ≤
      2^(s^3+2*s+((d^2+s^2)*R+(s^2*R+s^3))) := by
  let A (W : FiniteGrp.{0}) := C W ∧ Odd (Nat.card (Subgroup.center W))
  have hA : gWith A w ≤ 2^(s^3+2*s) :=
    (Higman.gWith_le_of_order_cover (P := A) (Q := C) (fun _ _ h => h.1)).trans hC
  rw [pow_add]
  apply (gWith_by_restricted_kernel_le A (fun W => HasOddCentralizerOver W n d R) w n _ ?_ ?_).trans
    (Nat.mul_le_mul_right _ hA)
  · rintro W W' D e ⟨T,hT,⟨⟨f,hf⟩,hR⟩,hr,⟨S⟩⟩
    let e' := Subgroup.centerCongr e
    let j := (MulEquiv.refl (MulAut (Multiplicative (Fin d → ZMod 2)))).prodCongr (MulAut.congr e.symm)
    exact ⟨T,by simpa only [Nat.card_congr e'.toEquiv] using hT,
      ⟨⟨j.toMonoidHom.comp f,j.injective.comp hf⟩,hR⟩,hr,⟨changeKernel e' S⟩⟩
  · intro W hW h
    exact odd_center_centralizer_fixed_le W hn hs h.2 (hW ▸ hw)
      ((Subgroup.center W).card_subgroup_dvd_card.trans (hW ▸ hwn))

def HasSmallCentralizerTerminal (C : FiniteGrp.{0} → Prop) (a s R : ℕ) (D : FiniteGrp.{0}) : Prop :=
  ∃ w ∈ (Icc 1 (2^s)).filter (· ∣ Nat.card D), ∃ d ≤ a,
    HasSmallCentralizerCell C w (Nat.card D) d R D

abbrev HasSmallSolvableCentralizerTerminal := HasSmallCentralizerTerminal (fun W => Group.IsSolvable W)

/-- The range of possible centralizer orders costs at most s bits. -/
theorem gWith_smallCentralizerTerminal_le (C : FiniteGrp.{0} → Prop) {a s R n : ℕ}
    (hn : 0 < n) (hs : oddPart n ≤ 2^s)
    (hcount : ∀ w, 0 < w → w ≤ 2^s → gWith C w ≤ 2^(s^3+2*s)) :
    gWith (HasSmallCentralizerTerminal C a s R) n ≤
      2^(a+3*s+(a^2+s^2)*R+(s^2*R+2*s^3)) := by
  classical
  let U := (Icc 1 (2^s)).filter (· ∣ n)
  let A (i : U × Fin (a+1)) := HasSmallCentralizerCell C i.1.val n i.2.val R
  have hrow (i : U × Fin (a+1)) :
      gWith (A i) n ≤ 2^(s^3+2*s+((a^2+s^2)*R+(s^2*R+s^3))) := by
    obtain ⟨hw,hwn⟩ := mem_filter.mp i.1.property
    obtain ⟨hp,hsz⟩ := mem_Icc.mp hw
    apply (small_centralizer_cell_le hn hs hsz hwn (hcount _ hp hsz)).trans
    exact Nat.pow_le_pow_right (by decide) (by gcongr; omega)
  have hcard : U.card ≤ 2^s := by
    exact (card_filter_le _ _).trans (by simp)
  calc
    _ ≤ ∑ i, gWith (A i) n := by
      apply Higman.gWith_le_sum_of_order_cover
      rintro D hD ⟨w,hw,d,hd,h⟩
      exact ⟨(⟨w,by simpa only [hD] using hw⟩,⟨d,by omega⟩),by simpa only [A,hD] using h⟩
    _ ≤ ∑ _ : U × Fin (a+1), 2^(s^3+2*s+((a^2+s^2)*R+(s^2*R+s^3))) :=
      sum_le_sum fun i _ => hrow i
    _ ≤ _ := by
      simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,nsmul_eq_mul]
      apply (Nat.mul_le_mul (Nat.mul_le_mul hcard (Nat.lt_two_pow_self (n:=a))) (le_refl _)).trans_eq
      simp only [←pow_add]
      congr 1
      omega

theorem gWith_smallSolvableCentralizerTerminal_le {a s R n : ℕ} (hn : 0 < n) (hs : oddPart n ≤ 2^s) :
    gWith (HasSmallSolvableCentralizerTerminal a s R) n ≤
      2^(a+3*s+(a^2+s^2)*R+(s^2*R+2*s^3)) :=
  gWith_smallCentralizerTerminal_le (fun W => Group.IsSolvable W) hn hs
    (fun _ hw hw' => gWith_solvable_le_binary_cubic_of_order_le hw hw')

end Erdos1160

/-- info: 'Erdos1160.gWith_smallSolvableCentralizerTerminal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_smallSolvableCentralizerTerminal_le
