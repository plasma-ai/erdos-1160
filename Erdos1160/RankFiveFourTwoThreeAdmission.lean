module

public import Erdos1160.RankFiveFourTwoThreeActions
public import Erdos1160.RankFiveFourTwoThreeInversionNormalize
public import Erdos1160.BinaryEchelonShearedActions
import Erdos1160.BinaryMarkedActionRange
public import Erdos1160.FourFourTwoNormLookup
import all Erdos1160.FourFourTwoEchelonBudget
import Erdos1160.Order1024RankFiveElementaryThirtyTwo

/-!
# Admission of the reduced action words for a noncentral mixed kernel
-/

@[expose] public section

open Subgroup GroupExtension

namespace Erdos1160

def RankFiveFourTwoThreeNoncentral (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ ¬ frattini P ≤ center P ∧ Nonempty (frattini P ≃* FourTwoThree.InversionFourTwoThreeKernel)

namespace FourTwoThree

local notation "𝔽" => ZMod 2
local notation "N" => InversionFourTwoThreeKernel
local notation "V" => ElementaryFrattiniSixteenKernel
local notation "Q" => RankFiveInversionBinaryQuotient
local notation "W" => FourFourTwoActionParameters

def pad : V →* W := AddMonoidHom.toMultiplicative
  { toFun := fun v => ![v 0,v 1,v 2,v 3,0,0]
    map_zero' := by ext i; fin_cases i <;> rfl
    map_add' := by intro v w; ext i; fin_cases i <;> rfl }

def cut : W →* V := AddMonoidHom.toMultiplicative
  { toFun := fun v => ![v 0,v 1,v 2,v 3]
    map_zero' := by ext i; fin_cases i <;> rfl
    map_add' := by intro v w; ext i; fin_cases i <;> rfl }

theorem cut_pad (v : V) : cut (pad v) = v := by
  apply Multiplicative.toAdd.injective
  funext i
  fin_cases i <;> rfl

noncomputable def action (nonflat : Bool) : W →* MulAut N :=
  if nonflat then lineAction else flatAction.comp cut

def actMap (nonflat : Bool) (s : W) (z : N) : N := if nonflat then lineMap s z else flatMap (cut s) z

theorem action_apply (b : Bool) (s : W) (z : N) : action b s z = actMap b s z := by
  cases b
  · exact flatAction_apply _ _
  · exact lineAction_apply _ _

def admissible (b : Bool) (w : Fin 5 → ℕ) : Prop :=
  if b then ∃ i j, w i / 8 ≠ 0 ∧ w j / 8 ≠ 0 ∧ w i / 8 ≠ w j / 8
  else (∀ i, w i < 16) ∧ ∃ i, 1 < w i

instance (b : Bool) (w : Fin 5 → ℕ) : Decidable (admissible b w) := by
  unfold admissible; infer_instance

private theorem projected_eq {s t : W} (h : fourFourTwoRowIndex s / 8 = fourFourTwoRowIndex t / 8)
    (z : N) : squareProjection (lineAction s z) = squareProjection (lineAction t z) := by
  have bits : ∀ a b : W, fourFourTwoRowIndex a / 8 = fourFourTwoRowIndex b / 8 →
      a.toAdd 3 = b.toAdd 3 ∧ a.toAdd 4 = b.toAdd 4 ∧ a.toAdd 5 = b.toAdd 5 := by decide +kernel
  obtain ⟨ha,hb,hc⟩ := bits s t h
  rw [lineAction_apply,lineAction_apply]
  unfold lineMap
  rw [map_mul,map_mul]
  apply congrArg (fun x => squareProjection z * x)
  apply (by decide +kernel : ∀ a b : Multiplicative (Fin 2 → 𝔽), a.toAdd 1 = b.toAdd 1 →
    squareProjection (lineInclusion a) = squareProjection (lineInclusion b))
  simp only [ha,hb,hc]
  rfl

private theorem flat_pair {s : W} (h : fourFourTwoRowIndex s ≤ 1) :
    action false s = 1 ∨ action false s = MulEquiv.inv N := by
  have hh : ∀ s : W, fourFourTwoRowIndex s ≤ 1 → s = 1 ∨ s = unpack 1 := by decide +kernel
  rcases hh s h with rfl | rfl
  · exact Or.inl (map_one _)
  · right
    apply MulEquiv.ext
    intro z
    rw [action_apply]
    exact (by decide +kernel : ∀ z : N, actMap false (unpack 1) z = z⁻¹) z

theorem action_chart_cover {P : FiniteGrp.{0}} (hP : Nat.card P = 1024) (h : RankFiveFourTwoThreeNoncentral P) :
    RankFiveFourTwoThreeInvertingFrattini P ∨
      ∃ (b : Bool) (c : BinaryEchelonCode 6), admissible b (fun i => fourFourTwoRowIndex (binaryEchelonMark c i)) ∧
        RankFiveAbelianActionChart (fun i => action b (binaryRowShear (binaryEchelonMark c) 0 1 i)) P := by
  obtain ⟨hr,hn,⟨u⟩⟩ := h
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* Q := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 5 → 𝔽)
    rw [← hr]; exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hker : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  obtain ⟨T,hT,hcases⟩ := exists_kernelShear_split hp S (S.range_inl_eq_ker_rightHom.trans hker)
  let φ := T.quotientActionOfCommKernel
  rcases hcases with hf | ⟨hmove, hline⟩
  · let g := (MonoidHom.ofInjective flatAction_injective).symm.toMonoidHom.comp
      (φ.codRestrict flatAction.range (fun x => hf ⟨x,rfl⟩))
    let q := pad.comp g
    have hg (x) : flatAction (g x) = φ x := MonoidHom.apply_ofInjective_symm flatAction_injective _
    have hq (x) : action false (q x) = φ x := by
      change flatAction (cut (pad (g x))) = φ x
      rw [cut_pad,hg]
    obtain ⟨c,_,⟨w,hw⟩,hchart⟩ := exists_binaryEchelonShearedActionCharts (action false) T q hq
    by_cases ha : ∃ i, 1 < fourFourTwoRowIndex (binaryEchelonMark c i)
    · right
      refine ⟨false,c,⟨fun i => ?_,ha⟩,hchart 0 1⟩
      change fourFourTwoRowIndex (binaryEchelonMark c i) < 16
      rw [← hw]
      exact (by decide +kernel : ∀ s : V, fourFourTwoRowIndex (pad s) < 16) _
    left
    push Not at ha
    have hpair := binaryMarked_in_pair φ w (MulEquiv.inv N) (by
      apply MulEquiv.ext; intro z; exact inv_inv z) (by
        intro i
        simp only [← hq]
        change action false (q (w (Multiplicative.ofAdd (Pi.single i 1)))) = 1 ∨
          action false (q (w (Multiplicative.ofAdd (Pi.single i 1)))) = MulEquiv.inv N
        rw [hw]
        exact flat_pair (ha i))
    have hκ (x : P) : T.conjAct x = φ (T.rightHom x) :=
      DFunLike.congr_fun T.conjAct_eq_quotientActionOfCommKernel_comp x
    refine ⟨T,hT,fun x => hκ x ▸ hpair _,?_⟩
    by_contra! hh
    apply hn
    rw [← hT]
    rintro _ ⟨z,rfl⟩
    apply Subgroup.mem_center_iff.mpr
    intro x
    have hi : T.conjAct x = 1 := ((hκ x).symm ▸ hpair _).resolve_right (hh x)
    have hcon := T.inl_conjAct_comm (e := x) (n := z)
    rw [hi,MulAut.one_apply] at hcon
    rw [← mul_inv_eq_iff_eq_mul]
    exact hcon.symm
  · rw [← lineAction_range] at hline
    let q := (MonoidHom.ofInjective lineAction_injective).symm.toMonoidHom.comp
      (φ.codRestrict lineAction.range (fun x => hline ⟨x,rfl⟩))
    have hq (x) : action true (q x) = φ x := MonoidHom.apply_ofInjective_symm lineAction_injective _
    obtain ⟨c,_,⟨w,hw⟩,hchart⟩ := exists_binaryEchelonShearedActionCharts (action true) T q hq
    obtain ⟨ψ,hψ,hcard,_⟩ := exists_projectedAction hp T hT
    have hψne : ψ ≠ 1 := by
      rintro rfl
      exact hmove fun a z => (hψ a z).symm
    obtain ⟨i,j,hi,hj,hij⟩ := exists_two_distinct_binaryMarked ψ w hψne hcard
    let f (k : Fin 5) := binaryEchelonMark c k
    let val (k : Fin 5) := ψ (w (binaryExtensionGenerator k))
    have hval (k : Fin 5) (z : N) : val k (squareProjection z) = squareProjection (lineAction (f k) z) := by
      rw [show val k = ψ (w (binaryExtensionGenerator k)) from rfl,hψ]
      change squareProjection (φ (w (Multiplicative.ofAdd (Pi.single k 1))) z) = _
      rw [← hq,hw]
      rfl
    have heq (k k' : Fin 5) (he : fourFourTwoRowIndex (f k) / 8 = fourFourTwoRowIndex (f k') / 8) :
        val k = val k' := by
      apply MulEquiv.ext
      intro v
      obtain ⟨z,rfl⟩ := squareProjection_surjective v
      rw [hval,hval,projected_eq he]
    have hz (k : Fin 5) (he : fourFourTwoRowIndex (f k) / 8 = 0) : val k = 1 := by
      apply MulEquiv.ext
      intro v
      obtain ⟨z,rfl⟩ := squareProjection_surjective v
      rw [hval,projected_eq (t := 1) (he.trans (by decide +kernel)), map_one]
      rfl
    exact Or.inr ⟨true,c,⟨i,j,fun he => hi (hz i he),fun he => hj (hz j he),fun he => hij (heq i j he)⟩,hchart 0 1⟩

end FourTwoThree

end Erdos1160
