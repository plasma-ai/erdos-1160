module

public import Erdos1160.FrattiniElementaryFourQuotientAction
public import Erdos1160.RankFiveMixedThirtyTwoActionTable
import Erdos1160.BinaryActionFour
import Erdos1160.ElementaryBinaryWordChart
import Erdos1160.RankSevenFrattiniAction
import all Erdos1160.RankFiveMixedSixteenActionCharts
import all Erdos1160.RankFiveMixedThirtyTwoActionTable

/-!
# Marked Frattini actions for the cyclic sixteen times cyclic two kernel

Fixation of the quotient by squares reduces the marked action of each
actual group to the checked binary action table.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

local notation "N" => MixedAbelianKernelThirtyTwo
local notation "Q" => RankFiveMixedBinaryQuotient

local instance : Fintype N := inferInstanceAs (Fintype (ZMod 16 × ZMod 2))
local instance : DecidableEq N := inferInstanceAs (DecidableEq (ZMod 16 × ZMod 2))

private local instance mixedThirtyTwoActionKleinFintype : Fintype Klein :=
  inferInstanceAs (Fintype (ZMod 2 × ZMod 2))
private local instance mixedThirtyTwoActionKleinDecidableEq : DecidableEq Klein :=
  inferInstanceAs (DecidableEq (ZMod 2 × ZMod 2))

private theorem mixedThirtyTwoExtension_range_rep {P : Type} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (S : GroupExtension N P Q) (hS : S.inl.range = frattini P) :
    ∀ a ∈ S.quotientActionOfCommKernel.range, ∃ i : Fin 8, mixedThirtyTwoAut i = a := by
  rintro _ ⟨q, rfl⟩
  obtain ⟨x, hx⟩ := S.rightHom_surjective q
  have hact : S.conjAct x = S.quotientActionOfCommKernel q := by
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx]
  have h2 : (S.conjAct x) ^ 2 = 1 := by
    rw [hact, ← map_pow, rankFiveMixedBinaryQuotient_square, map_one]
  have hKlein : Nat.card Klein = 4 := by
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  have hstable (g : P) (z : N) (hz : mixedThirtyTwoReduction z = 1) :
      mixedThirtyTwoReduction (S.conjAct g z) = 1 := by
    have hm : z ∈ mixedThirtyTwoReduction.ker := MonoidHom.mem_ker.mpr hz
    rw [mixedThirtyTwoReduction_ker] at hm
    obtain ⟨a, rfl⟩ := hm
    apply MonoidHom.mem_ker.mp
    rw [mixedThirtyTwoReduction_ker]
    exact ⟨S.conjAct g a, (map_pow (S.conjAct g) a 2).symm⟩
  have hfix := frattini_extension_fixes_elementary_four_quotient S hp hS mixedThirtyTwoReduction
    mixedThirtyTwoReduction_surjective hKlein (by decide +kernel) hstable x
  rw [← hact]
  exact mixedThirtyTwoAut_exhaustive (S.conjAct x) h2 hfix

attribute [local irreducible] mixedThirtyTwoAut mixedThirtyTwoRowHom

private theorem mixedThirtyTwoExtension_range_nontrivial {P : Type} [Group P] [Finite P]
    (hp : IsPGroup 2 P)
    (S : GroupExtension MixedAbelianKernelThirtyTwo P RankFiveMixedBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) (hn : ¬ frattini P ≤ center P) :
    ∃ i : Fin 8, i ≠ 0 ∧ mixedThirtyTwoAut i ∈ S.quotientActionOfCommKernel.range := by
  classical
  by_cases h : ∃ i : Fin 8, i ≠ 0 ∧ mixedThirtyTwoAut i ∈ S.quotientActionOfCommKernel.range
  · exact h
  exfalso
  apply hn
  intro a ha
  have ha' : a ∈ S.inl.range := (S.range_inl_eq_ker_rightHom.trans hS).symm ▸ ha
  obtain ⟨z, rfl⟩ := MonoidHom.mem_range.mp ha'
  apply mem_center_iff.mpr
  intro g
  have hrange : S.conjAct g ∈ S.quotientActionOfCommKernel.range := by
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply]
    exact ⟨_, rfl⟩
  have hΦ : S.inl.range = frattini P := S.range_inl_eq_ker_rightHom.trans hS
  obtain ⟨i, hi⟩ := mixedThirtyTwoExtension_range_rep hp S hΦ (S.conjAct g) hrange
  have hiMem : mixedThirtyTwoAut i ∈ S.quotientActionOfCommKernel.range := by
    rw [hi]
    exact hrange
  have hi' : i = 0 := by
    by_contra hne
    exact h ⟨i, hne, hiMem⟩
  have hact : S.conjAct g = 1 := by
    rw [← hi, hi', mixedThirtyTwoAut_zero]
  have hz := S.inl_conjAct_comm (e := g) (n := z)
  rw [hact, MulAut.one_apply] at hz
  exact (eq_mul_inv_iff_mul_eq.mp hz).symm

set_option maxHeartbeats 500000 in
private theorem mixedThirtyTwoExtension_chart_coordinates {P : Type} [Group P] [Finite P]
    (hp : IsPGroup 2 P)
    (S : GroupExtension MixedAbelianKernelThirtyTwo P RankFiveMixedBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) (hn : ¬ frattini P ≤ center P) :
    ∃ (j : Fin 15) (w : RankFiveMixedBinaryQuotient ≃* RankFiveMixedBinaryQuotient),
      ∀ i, S.quotientActionOfCommKernel (w (mixedSixteenBasisVector i)) =
        mixedThirtyTwoAut (mixedThirtyTwoChartIndex j i) := by
  classical
  let φ := S.quotientActionOfCommKernel
  have hΦ : S.inl.range = frattini P := S.range_inl_eq_ker_rightHom.trans hS
  have hrep (a : MulAut N) (ha : a ∈ φ.range) : ∃ i : Fin 8, mixedThirtyTwoAut i = a :=
    mixedThirtyTwoExtension_range_rep hp S hΦ a ha
  let b (i : Fin 8) : Bool := decide (mixedThirtyTwoAut i ∈ φ.range)
  have hb_iff (i : Fin 8) : b i = true ↔ mixedThirtyTwoAut i ∈ φ.range :=
    ⟨of_decide_eq_true, decide_eq_true⟩
  have hb0 : b 0 = true := by
    apply decide_eq_true
    rw [mixedThirtyTwoAut_zero]
    exact φ.range.one_mem
  have hb1 : ∃ i, i ≠ 0 ∧ b i = true := by
    obtain ⟨i, hi, hφ⟩ := mixedThirtyTwoExtension_range_nontrivial hp S hS hn
    exact ⟨i, hi, decide_eq_true hφ⟩
  have hbmul (i j : Fin 8) (hi : b i = true) (hj : b j = true) : b (i ^^^ j) = true := by
    apply decide_eq_true
    rw [mixedThirtyTwoAut_mul]
    exact φ.range.mul_mem (of_decide_eq_true hi) (of_decide_eq_true hj)
  obtain ⟨j, hj⟩ := mixedSixteenImageTable_cover b hb0 hb1 hbmul
  have hEq : φ.range = (mixedThirtyTwoRowHom j).range := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, hi⟩ := hrep a ha
      have hiMem : mixedThirtyTwoAut i ∈ φ.range := by rwa [hi]
      obtain ⟨v, hv⟩ := (hj i).mp ((hb_iff i).mpr hiMem)
      exact ⟨v, (mixedThirtyTwoRowHom_apply j v).trans ((congrArg mixedThirtyTwoAut hv).trans hi)⟩
    · rintro ⟨v, rfl⟩
      rw [mixedThirtyTwoRowHom_apply]
      exact (hb_iff _).mp ((hj _).mpr ⟨v, rfl⟩)
  let e : RowDomain j ≃* (mixedThirtyTwoRowHom j).range :=
    MonoidHom.ofInjective (mixedThirtyTwoRowHom_injective j)
  let k : φ.range ≃* RowDomain j := (MulEquiv.subgroupCongr hEq).trans e.symm
  obtain ⟨hDim, w, hw⟩ := exists_binary_action_coordinates φ k
  refine ⟨j, w, fun i => ?_⟩
  let q := φ.rangeRestrict (w (mixedSixteenBasisVector i))
  have hq : k q = Multiplicative.ofAdd
      (fun l : Fin (mixedSixteenChartRank j) => (Pi.single i (1 : ZMod 2) : Fin 5 → ZMod 2)
        (Fin.castLE hDim l)) :=
    Multiplicative.toAdd.injective (funext (hw (Pi.single i 1)))
  have hback : mixedThirtyTwoRowHom j (k q) = q.val := by
    change mixedThirtyTwoRowHom j (e.symm (MulEquiv.subgroupCongr hEq q)) = _
    exact congrArg Subtype.val (e.apply_symm_apply _)
  calc
    _ = mixedThirtyTwoRowHom j (k q) := hback.symm
    _ = mixedThirtyTwoAut (mixedThirtyTwoChartIndex j i) := by
      rw [mixedThirtyTwoRowHom_apply, hq]
      exact congrArg mixedThirtyTwoAut (mixedThirtyTwoChartIndex_basis j hDim i)

/-- A rank-five noncentral mixed abelian Frattini kernel admits one of the
fifteen marked binary action charts. -/
theorem rank_five_mixed_thirty_two_action_chart_cover (P : FiniteGrp.{0})
    (hP : Nat.card P = 1024) (hr : Group.rank P = 5)
    (hK : Nonempty ((frattini P) ≃* MixedAbelianKernelThirtyTwo)) (hn : ¬ frattini P ≤ center P) :
    ∃ (j : Fin 15)
      (S : GroupExtension MixedAbelianKernelThirtyTwo P RankFiveMixedBinaryQuotient) (x : Fin 5 → P),
      Function.Bijective (elementaryExtensionWord S x) ∧
        ∀ i, S.conjAct (x i) = mixedThirtyTwoAut (mixedThirtyTwoChartIndex j i) := by
  obtain ⟨u⟩ := hK
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* RankFiveMixedBinaryQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 5 → ZMod 2)
    rw [← hr]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hS : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  obtain ⟨j, w, hw⟩ := mixedThirtyTwoExtension_chart_coordinates hp S hS hn
  choose x hx using fun i : Fin 5 => S.rightHom_surjective (w (mixedSixteenBasisVector i))
  let T := remarkExtensionQuotient S w.symm
  have hT (i : Fin 5) : T.rightHom (x i) = mixedSixteenBasisVector i := by
    change w.symm (S.rightHom (x i)) = _
    rw [hx i, w.symm_apply_apply]
  refine ⟨j, T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hT, fun i => ?_⟩
  rw [remarkExtensionQuotient_conjAct, S.conjAct_eq_quotientActionOfCommKernel_comp,
    MonoidHom.comp_apply, hx i]
  exact hw i

end Erdos1160
