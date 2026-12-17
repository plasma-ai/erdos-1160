module

public import Erdos1160.FourFourActionRows
public import Erdos1160.FourTimesFourFrattiniAction
import all Erdos1160.FourTimesFourFrattiniAction
import Erdos1160.BinaryActionFour
import Erdos1160.ElementaryBinaryWordChart
import Erdos1160.RankSevenFrattiniAction

/-!
# Marked rank-five action charts over C4 × C4

The explicit matrix automorphisms identify the action image with an
XOR-closed subset. The selected basis of that subset prescribes the
quotient coordinates and the five lift actions.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup Finset

namespace Erdos1160

local instance fourFourMarkedKernelFintype : Fintype FourTimesFourKernel :=
  inferInstanceAs (Fintype (ZMod 4 × ZMod 4))
local instance fourFourMarkedKernelDecidableEq : DecidableEq FourTimesFourKernel :=
  inferInstanceAs (DecidableEq (ZMod 4 × ZMod 4))

private abbrev FourFourMarkedQuotient := Multiplicative (Fin 5 → ZMod 2)

private theorem fourFourMarkedQuotient_square (q : FourFourMarkedQuotient) : q ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • Multiplicative.toAdd q) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

private theorem fourTimesFourAut_xor (i j : Fin 16) :
    fourTimesFourAut (i ^^^ j) = fourTimesFourAut i * fourTimesFourAut j := by
  apply MulEquiv.ext
  exact (by decide +kernel : ∀ (a b : Fin 16) (z : FourTimesFourKernel),
    fourTimesFourActionMap (a ^^^ b) z = fourTimesFourActionMap a (fourTimesFourActionMap b z)) i j

private abbrev FourFourMarkedRowDomain (j : Fin 66) :=
  Multiplicative (Fin (fourFourActionRowRank j) → ZMod 2)

private local instance fourFourMarkedRowFintype (j : Fin 66) : Fintype (FourFourMarkedRowDomain j) :=
  inferInstanceAs (Fintype (Fin (fourFourActionRowRank j) → ZMod 2))
private local instance fourFourMarkedRowDecidableEq (j : Fin 66) : DecidableEq (FourFourMarkedRowDomain j) :=
  inferInstanceAs (DecidableEq (Fin (fourFourActionRowRank j) → ZMod 2))

private def fourFourMarkedRowComponent (j : Fin 66) (v : FourFourMarkedRowDomain j) (i : Fin 5) : Fin 16 :=
  if h : i.val < fourFourActionRowRank j then
    if v.toAdd ⟨i.val, h⟩ = 1 then fourFourActionRowBasis j i else 0
  else 0

private def fourFourMarkedRowValue (j : Fin 66) (v : FourFourMarkedRowDomain j) : Fin 16 :=
  (fourFourMarkedRowComponent j v 0 ^^^ fourFourMarkedRowComponent j v 1) ^^^
    (fourFourMarkedRowComponent j v 2 ^^^ fourFourMarkedRowComponent j v 3)

private theorem fourFourMarkedRowComponent_mul (j : Fin 66)
    (v w : FourFourMarkedRowDomain j) (i : Fin 5) :
    fourFourMarkedRowComponent j (v * w) i =
      fourFourMarkedRowComponent j v i ^^^ fourFourMarkedRowComponent j w i := by
  unfold fourFourMarkedRowComponent
  by_cases h : i.val < fourFourActionRowRank j
  · simp only [dite_eq_left h]
    change (if v.toAdd ⟨i.val, h⟩ + w.toAdd ⟨i.val, h⟩ = 1 then fourFourActionRowBasis j i else 0) =
      (if v.toAdd ⟨i.val, h⟩ = 1 then fourFourActionRowBasis j i else 0) ^^^
        (if w.toAdd ⟨i.val, h⟩ = 1 then fourFourActionRowBasis j i else 0)
    exact (by decide +kernel : ∀ (a b : ZMod 2) (c : Fin 16),
      (if a + b = 1 then c else 0) = (if a = 1 then c else 0) ^^^ (if b = 1 then c else 0))
      _ _ _
  · simp only [dite_eq_right h, Fin.xor_self]

private theorem fourFourMarkedRowValue_mul (j : Fin 66) (v w : FourFourMarkedRowDomain j) :
    fourFourMarkedRowValue j (v * w) = fourFourMarkedRowValue j v ^^^ fourFourMarkedRowValue j w := by
  let : Std.Associative ((· ^^^ ·) : Fin 16 → Fin 16 → Fin 16) := ⟨Fin.xor_assoc (n := 4) rfl⟩
  let : Std.Commutative ((· ^^^ ·) : Fin 16 → Fin 16 → Fin 16) := ⟨Fin.xor_comm⟩
  simp only [fourFourMarkedRowValue, fourFourMarkedRowComponent_mul]
  ac_rfl

private noncomputable def fourFourMarkedRowHom (j : Fin 66) : FourFourMarkedRowDomain j →* MulAut FourTimesFourKernel where
  toFun v := fourTimesFourAut (fourFourMarkedRowValue j v)
  map_one' := by
    have h := (by decide +kernel : ∀ r : Fin 66, fourFourMarkedRowValue r 1 = 0) j
    change fourTimesFourAut (fourFourMarkedRowValue j 1) = 1
    rw [h, fourTimesFourAut_zero]
  map_mul' v w := by
    change fourTimesFourAut (fourFourMarkedRowValue j (v * w)) =
      fourTimesFourAut (fourFourMarkedRowValue j v) * fourTimesFourAut (fourFourMarkedRowValue j w)
    rw [fourFourMarkedRowValue_mul, fourTimesFourAut_xor]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem fourFourMarkedRow_span :
    ∀ (r : Fin 66) (a : Fin 16), a ∈ fourFourActionRowSpan r ↔
      ∃ v : FourFourMarkedRowDomain r, fourFourMarkedRowValue r v = a := by
  decide +kernel

private theorem fourFourMarkedRowHom_injective (j : Fin 66) :
    Function.Injective (fourFourMarkedRowHom j) := by
  let f (v : FourFourMarkedRowDomain j) : fourFourActionRowSpan j :=
    ⟨fourFourMarkedRowValue j v, (fourFourMarkedRow_span j _).mpr ⟨v, rfl⟩⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨a, ha⟩
    obtain ⟨v, hv⟩ := (fourFourMarkedRow_span j a).mp ha
    exact ⟨v, Subtype.ext hv⟩
  have hcard : Fintype.card (FourFourMarkedRowDomain j) = Fintype.card (fourFourActionRowSpan j) := by
    change Fintype.card (Fin (fourFourActionRowRank j) → ZMod 2) = _
    rw [Fintype.card_coe, fourFourActionRowSpan_card, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hinj := ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩).1
  intro a b h
  exact hinj (Subtype.ext (fourTimesFourAut_injective h))

private abbrev fourFourMarkedBasis (i : Fin 5) : FourFourMarkedQuotient :=
  Multiplicative.ofAdd (Pi.single i 1)

private theorem fourFourActionRowRank_le_five (j : Fin 66) : fourFourActionRowRank j ≤ 5 :=
  (fourFourActionRowRank_range j).2.trans (by decide)

private theorem fourFourMarkedRow_basis (j : Fin 66) (hDim : fourFourActionRowRank j ≤ 5)
    (i : Fin 5) :
    fourFourMarkedRowValue j (Multiplicative.ofAdd
      (fun k : Fin (fourFourActionRowRank j) => (Pi.single i (1 : ZMod 2) : Fin 5 → ZMod 2)
        (Fin.castLE hDim k))) = fourFourActionRowBasis j i :=
  (by decide +kernel : ∀ (r : Fin 66) (a : Fin 5),
    fourFourMarkedRowValue r (Multiplicative.ofAdd
      (fun k : Fin (fourFourActionRowRank r) => (Pi.single a (1 : ZMod 2) : Fin 5 → ZMod 2)
        (Fin.castLE (fourFourActionRowRank_le_five r) k))) = fourFourActionRowBasis r a) j i

private theorem fourFourMarkedExtension_range_rep {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 512)
    (S : GroupExtension FourTimesFourKernel P FourFourMarkedQuotient)
    (hS : S.rightHom.ker = frattini P) :
    ∀ a ∈ S.quotientActionOfCommKernel.range, ∃ i : Fin 16, fourTimesFourAut i = a := by
  rintro _ ⟨q, rfl⟩
  obtain ⟨x, hx⟩ := S.rightHom_surjective q
  have hΦ := S.range_inl_eq_ker_rightHom.trans hS
  obtain ⟨i, hi⟩ := fourTimesFour_frattini_actions hP S hΦ fourFourMarkedQuotient_square x
  rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx] at hi
  exact ⟨i, hi⟩

private theorem fourFourMarkedExtension_range_nontrivial {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 512)
    (S : GroupExtension FourTimesFourKernel P FourFourMarkedQuotient)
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
  obtain ⟨i, hi⟩ := fourFourMarkedExtension_range_rep hP S hS _ hrange
  have hi' : i = 0 := by
    by_contra hne
    exact h i hne (hi.symm ▸ hrange)
  have hact : S.conjAct g = 1 := by
    rw [← hi, hi', fourTimesFourAut_zero]
  have hz := S.inl_conjAct_comm (e := g) (n := z)
  rw [hact, MulAut.one_apply] at hz
  exact (eq_mul_inv_iff_mul_eq.mp hz).symm

private theorem fourFourMarkedExtension_chart_coordinates {P : Type*} [Group P] [Finite P]
    (hP : Nat.card P = 512)
    (S : GroupExtension FourTimesFourKernel P FourFourMarkedQuotient)
    (hS : S.rightHom.ker = frattini P) (hn : ¬ frattini P ≤ center P) :
    ∃ (j : Fin 66) (w : FourFourMarkedQuotient ≃* FourFourMarkedQuotient),
      Nat.card S.quotientActionOfCommKernel.range = 2 ^ fourFourActionRowRank j ∧
      ∀ i, S.quotientActionOfCommKernel (w (fourFourMarkedBasis i)) =
        fourTimesFourAut (fourFourActionRowBasis j i) := by
  classical
  let φ := S.quotientActionOfCommKernel
  let H : Finset (Fin 16) := Finset.univ.filter fun i => fourTimesFourAut i ∈ φ.range
  have hH (i : Fin 16) : i ∈ H ↔ fourTimesFourAut i ∈ φ.range := by simp [H]
  have h0 : 0 ∈ H := by
    apply (hH 0).mpr
    rw [fourTimesFourAut_zero]
    exact φ.range.one_mem
  have hne : H ≠ {0} := by
    obtain ⟨i, hi, hφ⟩ := fourFourMarkedExtension_range_nontrivial hP S hS hn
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
      obtain ⟨i, hi⟩ := fourFourMarkedExtension_range_rep hP S hS a ha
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
  let q := φ.rangeRestrict (w (fourFourMarkedBasis i))
  have hq : k q = Multiplicative.ofAdd
      (fun l : Fin (fourFourActionRowRank j) => (Pi.single i (1 : ZMod 2) : Fin 5 → ZMod 2)
        (Fin.castLE hDim l)) :=
    Multiplicative.toAdd.injective (funext (hw (Pi.single i 1)))
  have hback : fourFourMarkedRowHom j (k q) = q.val := by
    change fourFourMarkedRowHom j (e.symm (MulEquiv.subgroupCongr heq q)) = _
    exact congrArg Subtype.val (e.apply_symm_apply _)
  calc
    _ = fourFourMarkedRowHom j (k q) := hback.symm
    _ = fourTimesFourAut (fourFourActionRowBasis j i) := by
      rw [hq]
      exact congrArg fourTimesFourAut (fourFourMarkedRow_basis j hDim i)

private theorem rank_five_four_times_four_action_chart_cover (P : FiniteGrp.{0})
    (hP : Nat.card P = 512) (hr : Group.rank P = 5)
    (hK : Nonempty ((frattini P) ≃* FourTimesFourKernel)) (hn : ¬ frattini P ≤ center P) :
    ∃ (j : Fin 66)
      (S : GroupExtension FourTimesFourKernel P FourFourMarkedQuotient) (x : Fin 5 → P),
      Nat.card S.quotientActionOfCommKernel.range = 2 ^ fourFourActionRowRank j ∧
      S.rightHom.ker = frattini P ∧ Function.Bijective (elementaryExtensionWord S x) ∧
        ∀ i, S.conjAct (x i) = fourTimesFourAut (fourFourActionRowBasis j i) := by
  obtain ⟨u⟩ := hK
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 9) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* FourFourMarkedQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 5 → ZMod 2)
    rw [← hr]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hS : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  obtain ⟨j, w, hcard, hw⟩ := fourFourMarkedExtension_chart_coordinates hP S hS hn
  choose x hx using fun i : Fin 5 => S.rightHom_surjective (w (fourFourMarkedBasis i))
  let T := remarkExtensionQuotient S w.symm
  have hT (i : Fin 5) : T.rightHom (x i) = fourFourMarkedBasis i := by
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

end Erdos1160

/-- info: '_private.Erdos1160.FourTimesFourRankFiveActionCharts.0.Erdos1160.rank_five_four_times_four_action_chart_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_five_four_times_four_action_chart_cover
