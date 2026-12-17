module

public import Erdos1160.FourTimesFourFrattiniAction
public import Erdos1160.FourFourActionRows
import all Erdos1160.FourTimesFourFrattiniAction
import all Erdos1160.FourTimesFourRankFiveActionCharts
import all Erdos1160.FourTimesFourRankFiveCyclicCharts
import all Erdos1160.FourTimesFourCyclicConjugacy
import all Erdos1160.Order1024FrattiniKernelSquares
import Erdos1160.BinaryActionFour
import Erdos1160.ElementaryBinaryWordChart
import Erdos1160.RankSevenFrattiniAction
import Erdos1160.SingleActiveExtension

/-!
# Marked rank-six actions over C4 × C4

The square-fixing action uses the existing sixty-six binary rows. A
sixth passive lift extends each row. At centralizer index two, kernel
coordinates leave the projection and inversion marks.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup Finset

namespace Erdos1160

local instance rankSixFourFourKernelFintype : Fintype FourTimesFourKernel :=
  inferInstanceAs (Fintype (ZMod 4 × ZMod 4))
local instance rankSixFourFourKernelDecidableEq : DecidableEq FourTimesFourKernel :=
  inferInstanceAs (DecidableEq (ZMod 4 × ZMod 4))

/-- Rank-six groups with noncentral Frattini subgroup of type C4 × C4. -/
def RankSixFourFourNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 6 ∧ Nonempty ((frattini P) ≃* FourTimesFourKernel) ∧ ¬ frattini P ≤ center P

private abbrev FourFourRankSixQuotient := Multiplicative (Fin 6 → ZMod 2)

private theorem fourFourRankSixQuotient_square (q : FourFourRankSixQuotient) : q ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • Multiplicative.toAdd q) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

private def fourFourRankSixActionRowBasis (j : Fin 66) (i : Fin 6) : Fin 16 :=
  if h : i.val < 5 then fourFourActionRowBasis j ⟨i.val, h⟩ else 0

private abbrev fourFourRankSixBasis (i : Fin 6) : FourFourRankSixQuotient :=
  Multiplicative.ofAdd (Pi.single i 1)

private theorem fourFourActionRowRank_le_six (j : Fin 66) : fourFourActionRowRank j ≤ 6 :=
  (fourFourActionRowRank_range j).2.trans (by decide)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem fourFourRankSixRow_basis (j : Fin 66) (hDim : fourFourActionRowRank j ≤ 6)
    (i : Fin 6) :
    fourFourMarkedRowValue j (Multiplicative.ofAdd
      (fun k : Fin (fourFourActionRowRank j) => (Pi.single i (1 : ZMod 2) : Fin 6 → ZMod 2)
        (Fin.castLE hDim k))) = fourFourRankSixActionRowBasis j i :=
  (by decide +kernel : ∀ (r : Fin 66) (a : Fin 6),
    fourFourMarkedRowValue r (Multiplicative.ofAdd
      (fun k : Fin (fourFourActionRowRank r) => (Pi.single a (1 : ZMod 2) : Fin 6 → ZMod 2)
        (Fin.castLE (fourFourActionRowRank_le_six r) k))) = fourFourRankSixActionRowBasis r a) j i

private theorem rankSix_fourTimesFour_frattini_actions {P Q : Type*}
    [Group P] [Finite P] [CommGroup Q]
    (hP : Nat.card P = 1024) (S : GroupExtension FourTimesFourKernel P Q)
    (hΦ : S.inl.range = frattini P) (hQ : ∀ q : Q, q ^ 2 = 1) (x : P) :
    ∃ i : Fin 16, fourTimesFourAut i = S.conjAct x := by
  have hfour : ∀ a : FourTimesFourKernel, a ^ 4 = 1 := by decide +kernel
  exact fourTimesFourAut_is_exhaustive _ (order1024_frattini_extension_fixes_kernel_squares
    hP S hΦ hQ hfour fourTimesFour_card_square_range x)

private theorem rankSixFourFourExtension_range_rep {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 1024)
    (S : GroupExtension FourTimesFourKernel P FourFourRankSixQuotient)
    (hS : S.rightHom.ker = frattini P) :
    ∀ a ∈ S.quotientActionOfCommKernel.range, ∃ i : Fin 16, fourTimesFourAut i = a := by
  rintro _ ⟨q, rfl⟩
  obtain ⟨x, hx⟩ := S.rightHom_surjective q
  have hΦ := S.range_inl_eq_ker_rightHom.trans hS
  obtain ⟨i, hi⟩ := rankSix_fourTimesFour_frattini_actions hP S hΦ fourFourRankSixQuotient_square x
  rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx] at hi
  exact ⟨i, hi⟩

private theorem rankSixFourFourExtension_range_nontrivial {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 1024)
    (S : GroupExtension FourTimesFourKernel P FourFourRankSixQuotient)
    (hS : S.rightHom.ker = frattini P) (hn : ¬ frattini P ≤ center P) :
    ∃ i : Fin 16, i ≠ 0 ∧ fourTimesFourAut i ∈ S.quotientActionOfCommKernel.range := by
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
  obtain ⟨i, hi⟩ := rankSixFourFourExtension_range_rep hP S hS _ hrange
  have hi' : i = 0 := by
    by_contra hne
    exact h i hne (hi.symm ▸ hrange)
  have hact : S.conjAct g = 1 := by
    rw [← hi, hi', fourTimesFourAut_zero]
  have hz := S.inl_conjAct_comm (e := g) (n := z)
  rw [hact, MulAut.one_apply] at hz
  exact (eq_mul_inv_iff_mul_eq.mp hz).symm

private theorem rankSixFourFourExtension_chart_coordinates {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 1024)
    (S : GroupExtension FourTimesFourKernel P FourFourRankSixQuotient)
    (hS : S.rightHom.ker = frattini P) (hn : ¬ frattini P ≤ center P) :
    ∃ (j : Fin 66) (w : FourFourRankSixQuotient ≃* FourFourRankSixQuotient),
      Nat.card S.quotientActionOfCommKernel.range = 2 ^ fourFourActionRowRank j ∧
      ∀ i, S.quotientActionOfCommKernel (w (fourFourRankSixBasis i)) =
        fourTimesFourAut (fourFourRankSixActionRowBasis j i) := by
  classical
  let φ := S.quotientActionOfCommKernel
  let H : Finset (Fin 16) := Finset.univ.filter fun i => fourTimesFourAut i ∈ φ.range
  have hH (i : Fin 16) : i ∈ H ↔ fourTimesFourAut i ∈ φ.range := by simp [H]
  have h0 : 0 ∈ H := by
    apply (hH 0).mpr
    rw [fourTimesFourAut_zero]
    exact φ.range.one_mem
  have hne : H ≠ {0} := by
    obtain ⟨i, hi, hφ⟩ := rankSixFourFourExtension_range_nontrivial hP S hS hn
    intro h
    have hin := (hH i).mpr hφ
    rw [h, Finset.mem_singleton] at hin
    exact hi hin
  have hclose (a : Fin 16) (ha : a ∈ H) (b : Fin 16) (hb : b ∈ H) : a ^^^ b ∈ H := by
    apply (hH _).mpr
    rw [fourTimesFourAut_xor]
    exact φ.range.mul_mem ((hH a).mp ha) ((hH b).mp hb)
  obtain ⟨j, hj⟩ := exists_fourFourActionRow H h0 hclose hne
  have heq : φ.range = (fourFourMarkedRowHom j).range := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, hi⟩ := rankSixFourFourExtension_range_rep hP S hS a ha
      have hin := (hH i).mpr (hi.symm ▸ ha)
      obtain ⟨v, hv⟩ := (fourFourMarkedRow_span j i).mp (hj.symm ▸ hin)
      exact ⟨v, (congrArg fourTimesFourAut hv).trans hi⟩
    · rintro ⟨v, rfl⟩
      apply (hH _).mp
      rw [← hj]
      exact (fourFourMarkedRow_span j _).mpr ⟨v, rfl⟩
  let e := MonoidHom.ofInjective (fourFourMarkedRowHom_injective j)
  let k : φ.range ≃* FourFourMarkedRowDomain j := (MulEquiv.subgroupCongr heq).trans e.symm
  have hcard : Nat.card φ.range = 2 ^ fourFourActionRowRank j := by
    rw [Nat.card_congr k.toEquiv, Nat.card_congr Multiplicative.toAdd,
      Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  obtain ⟨hDim, w, hw⟩ := exists_binary_action_coordinates φ k
  refine ⟨j, w, hcard, fun i => ?_⟩
  let q := φ.rangeRestrict (w (fourFourRankSixBasis i))
  have hq : k q = Multiplicative.ofAdd
      (fun l : Fin (fourFourActionRowRank j) => (Pi.single i (1 : ZMod 2) : Fin 6 → ZMod 2)
        (Fin.castLE hDim l)) :=
    Multiplicative.toAdd.injective (funext (hw (Pi.single i 1)))
  have hback : fourFourMarkedRowHom j (k q) = q.val := by
    change fourFourMarkedRowHom j (e.symm (MulEquiv.subgroupCongr heq q)) = _
    exact congrArg Subtype.val (e.apply_symm_apply _)
  calc
    _ = fourFourMarkedRowHom j (k q) := hback.symm
    _ = fourTimesFourAut (fourFourRankSixActionRowBasis j i) := by
      rw [hq]
      exact congrArg fourTimesFourAut (fourFourRankSixRow_basis j hDim i)

private theorem rank_six_four_times_four_action_chart_cover (P : FiniteGrp.{0})
    (hP : Nat.card P = 1024) (hr : Group.rank P = 6)
    (hK : Nonempty ((frattini P) ≃* FourTimesFourKernel)) (hn : ¬ frattini P ≤ center P) :
    ∃ (j : Fin 66)
      (S : GroupExtension FourTimesFourKernel P FourFourRankSixQuotient) (x : Fin 6 → P),
      Nat.card S.quotientActionOfCommKernel.range = 2 ^ fourFourActionRowRank j ∧
      S.rightHom.ker = frattini P ∧ Function.Bijective (elementaryExtensionWord S x) ∧
        ∀ i, S.conjAct (x i) = fourTimesFourAut (fourFourRankSixActionRowBasis j i) := by
  obtain ⟨u⟩ := hK
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* FourFourRankSixQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 6 → ZMod 2)
    rw [← hr]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hS : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  obtain ⟨j, w, hcard, hw⟩ := rankSixFourFourExtension_chart_coordinates hP S hS hn
  choose x hx using fun i : Fin 6 => S.rightHom_surjective (w (fourFourRankSixBasis i))
  let T := remarkExtensionQuotient S w.symm
  have hT (i : Fin 6) : T.rightHom (x i) = fourFourRankSixBasis i := by
    change w.symm (S.rightHom (x i)) = _
    rw [hx i, w.symm_apply_apply]
  have hTker : T.rightHom.ker = frattini P := by
    change (w.symm.toMonoidHom.comp S.rightHom).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ w.symm.injective, hS]
  have hTcard : Nat.card T.quotientActionOfCommKernel.range = 2 ^ fourFourActionRowRank j := by
    rw [card_extension_commKernel_action_range, T.range_inl_eq_ker_rightHom, hTker]
    rwa [card_extension_commKernel_action_range, S.range_inl_eq_ker_rightHom, hS] at hcard
  refine ⟨j, T, x, hTcard, hTker, elementaryExtensionWord_bijective_of_binary_lifts T x hT, fun i => ?_⟩
  rw [remarkExtensionQuotient_conjAct, S.conjAct_eq_quotientActionOfCommKernel_comp,
    MonoidHom.comp_apply, hx i]
  exact hw i

private theorem rank_six_four_four_cyclic_chart_cover (P : FiniteGrp.{0})
    (hP : Nat.card P = 1024) (hr : RankSixFourFourNoncentralFrattini P)
    (hi : (centralizer (frattini P : Set P)).index = 2) :
    ∃ (i : Fin 16) (S : GroupExtension FourTimesFourKernel P FourFourRankSixQuotient) (x : Fin 6 → P),
      fourFourCyclicIndex i ∧ Function.Bijective (elementaryExtensionWord S x) ∧
      S.conjAct (x 0) = fourTimesFourAut i ∧ ∀ j ≠ 0, S.conjAct (x j) = 1 := by
  obtain ⟨d, ⟨u⟩, _⟩ := hr
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* FourFourRankSixQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 6 → ZMod 2)
    rw [← d]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hker : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  have hΦ := S.range_inl_eq_ker_rightHom.trans hker
  let φ := S.quotientActionOfCommKernel
  have hφ : Nat.card φ.range = 2 := by
    change Nat.card S.quotientActionOfCommKernel.range = _
    rw [card_extension_commKernel_action_range, hΦ]
    exact hi
  obtain ⟨w, α, hα, _, hfirst, hrest⟩ := exists_single_active_binary_action 5 φ hφ
  choose x hx using fun j : Fin 6 => S.rightHom_surjective (w (Multiplicative.ofAdd (Pi.single j 1)))
  let T := remarkExtensionQuotient S w.symm
  have hT (j : Fin 6) : T.rightHom (x j) = Multiplicative.ofAdd (Pi.single j 1) := by
    change w.symm (S.rightHom (x j)) = _
    rw [hx j, w.symm_apply_apply]
  have hact (j : Fin 6) :
      S.conjAct (x j) = φ (w (Multiplicative.ofAdd (Pi.single j 1))) := by
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx j]
  obtain ⟨i, hii⟩ := rankSix_fourTimesFour_frattini_actions hP S hΦ fourFourRankSixQuotient_square (x 0)
  have hei : fourTimesFourAut i = α := hii.trans ((hact 0).trans hfirst)
  have hi₀ : i ≠ 0 := by
    intro h
    subst i
    exact hα (hei.symm.trans fourTimesFourAut_zero)
  obtain ⟨β, hβne, hβunique⟩ := (Nat.card_eq_two_iff' (1 : φ.range)).mp hφ
  have hβ : β.val = fourTimesFourAut i := by
    let a := φ.rangeRestrict (S.rightHom (x 0))
    have heq : a.val = fourTimesFourAut i := by
      change φ (S.rightHom (x 0)) = _
      rw [hx 0, hfirst, hei]
    have hne : a ≠ 1 := by
      intro h
      apply hα
      exact hei.symm.trans (heq.symm.trans (congrArg Subtype.val h))
    exact (congrArg Subtype.val (hβunique a hne)).symm.trans heq
  have hposs (y : P) : S.conjAct y = 1 ∨ S.conjAct y = fourTimesFourAut i := by
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply]
    let a := φ.rangeRestrict (S.rightHom y)
    by_cases ha : a = 1
    · exact Or.inl (congrArg Subtype.val ha)
    · exact Or.inr ((congrArg Subtype.val (hβunique a ha)).trans hβ)
  have hgood := fourFour_cyclic_action_index hp S hΦ fourFourRankSixQuotient_square (x 0)
    i hi₀ hii.symm hposs
  exact ⟨i, T, x, hgood, elementaryExtensionWord_bijective_of_binary_lifts T x hT,
    by rw [remarkExtensionQuotient_conjAct]; exact hii.symm,
    fun j hj => by rw [remarkExtensionQuotient_conjAct, hact j, hrest j hj]⟩

private theorem rank_six_four_four_action_chart_change_kernel {N P Q : Type} [Group N] [Group P] [Group Q]
    (S : GroupExtension N P Q) (x : Fin 6 → P)
    (hword : Function.Bijective (elementaryExtensionWord S x)) (u : MulAut N) :
    ∃ T : GroupExtension N P Q, T.rightHom = S.rightHom ∧
      Function.Bijective (elementaryExtensionWord T x) ∧
      ∀ p : P, T.conjAct p = MulAut.conj u (S.conjAct p) := by
  let T := changeKernel u.symm S
  let w : N × OrderedExtensionWords (Fin 6) ≃ N × OrderedExtensionWords (Fin 6) :=
    Equiv.prodCongr u.symm.toEquiv (Equiv.refl _)
  refine ⟨T, rfl, ?_, fun p => ?_⟩
  · exact show Function.Bijective ((elementaryExtensionWord S x) ∘ w) from
      hword.comp w.bijective
  · apply MulEquiv.ext
    intro a
    apply T.inl_injective
    rw [T.inl_conjAct_comm]
    change p * S.inl (u.symm a) * p⁻¹ =
      S.inl (u.symm ((MulAut.conj u) (S.conjAct p) a))
    simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply, u.symm_apply_apply]
    exact (S.inl_conjAct_comm (e := p) (n := u.symm a)).symm

private theorem rank_six_four_four_two_cyclic_charts (P : FiniteGrp.{0})
    (hP : Nat.card P = 1024) (hr : RankSixFourFourNoncentralFrattini P)
    (hi : (centralizer (frattini P : Set P)).index = 2) :
    ∃ (i : Fin 16) (S : GroupExtension FourTimesFourKernel P FourFourRankSixQuotient) (x : Fin 6 → P),
      (i = 1 ∨ i = 9) ∧ Function.Bijective (elementaryExtensionWord S x) ∧
      S.conjAct (x 0) = fourTimesFourAut i ∧ ∀ j ≠ 0, S.conjAct (x j) = 1 := by
  obtain ⟨i, S, x, hi, hword, ha, hp⟩ := rank_six_four_four_cyclic_chart_cover P hP hr hi
  rcases fourFourCyclicIndex_conjugate_or_inversion hi with rfl | ⟨u, hu⟩
  · exact ⟨9, S, x, Or.inr rfl, hword, ha, hp⟩
  · obtain ⟨T, _, hTw, hact⟩ := rank_six_four_four_action_chart_change_kernel S x hword u
    refine ⟨1, T, x, Or.inl rfl, hTw, ?_, fun j hj => ?_⟩
    · rw [hact, ha, hu]
    · rw [hact, hp j hj, map_one]

end Erdos1160
