module

public import Erdos1160.RankFiveMixedSixteenChartData
import Erdos1160.BinaryActionFour
import Erdos1160.ElementaryBinaryWordChart

/-!
# Action charts for the mixed abelian Frattini kernel of order sixteen

The even automorphism indices form a binary group of order eight. The
fifteen rows give bases of its nontrivial subgroups.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

local instance mixedSixteenChartKernelFintype : Fintype MixedAbelianKernelSixteen :=
  inferInstanceAs (Fintype (ZMod 8 × ZMod 2))

local instance mixedSixteenChartKernelDecidableEq : DecidableEq MixedAbelianKernelSixteen :=
  inferInstanceAs (DecidableEq (ZMod 8 × ZMod 2))

private def mixedSixteenEvenIndex (i : Fin 8) : Fin 16 :=
  ⟨2 * i.val, by omega⟩

private abbrev mixedSixteenEvenAut (i : Fin 8) :=
  mixedSixteenAut (mixedSixteenEvenIndex i)

private theorem mixedSixteenEvenAut_zero : mixedSixteenEvenAut 0 = 1 :=
  mixedSixteenAut_zero

private theorem mixedSixteenEvenAut_mul (i j : Fin 8) :
    mixedSixteenEvenAut (i ^^^ j) = mixedSixteenEvenAut i * mixedSixteenEvenAut j := by
  apply MulEquiv.ext
  exact (by decide +kernel : ∀ (a b : Fin 8) (z : MixedAbelianKernelSixteen),
    mixedSixteenMap (mixedSixteenEvenIndex (a ^^^ b)) z =
      mixedSixteenMap (mixedSixteenEvenIndex a) (mixedSixteenMap (mixedSixteenEvenIndex b) z)) i j

private abbrev RowDomain (j : Fin 15) :=
  Multiplicative (Fin (mixedSixteenChartRank j) → ZMod 2)

private local instance mixedSixteenRowFintype (j : Fin 15) : Fintype (RowDomain j) :=
  inferInstanceAs (Fintype (Fin (mixedSixteenChartRank j) → ZMod 2))

private local instance mixedSixteenRowDecidableEq (j : Fin 15) : DecidableEq (RowDomain j) :=
  inferInstanceAs (DecidableEq (Fin (mixedSixteenChartRank j) → ZMod 2))

private def mixedSixteenRowComponent (j : Fin 15) (v : RowDomain j) (i : Fin 5) : Fin 8 :=
  if h : i.val < mixedSixteenChartRank j then
    if v.toAdd ⟨i.val, h⟩ = 1 then Fin.ofNat 8 ((mixedSixteenChartRow j i).val / 2) else 0
  else 0

private def mixedSixteenRowValue (j : Fin 15) (v : RowDomain j) : Fin 8 :=
  mixedSixteenRowComponent j v 0 ^^^ (mixedSixteenRowComponent j v 1 ^^^ mixedSixteenRowComponent j v 2)

private def mixedSixteenRowHom (j : Fin 15) : RowDomain j →* MulAut MixedAbelianKernelSixteen where
  toFun v := mixedSixteenEvenAut (mixedSixteenRowValue j v)
  map_one' := by
    have h := (by decide +kernel : ∀ r : Fin 15, mixedSixteenRowValue r 1 = 0) j
    change mixedSixteenEvenAut (mixedSixteenRowValue j 1) = 1
    rw [h, mixedSixteenEvenAut_zero]
  map_mul' v w := by
    have h := (by decide +kernel : ∀ (r : Fin 15) (a b : RowDomain r),
      mixedSixteenRowValue r (a * b) = mixedSixteenRowValue r a ^^^ mixedSixteenRowValue r b) j v w
    change mixedSixteenEvenAut (mixedSixteenRowValue j (v * w)) =
      mixedSixteenEvenAut (mixedSixteenRowValue j v) * mixedSixteenEvenAut (mixedSixteenRowValue j w)
    rw [h, mixedSixteenEvenAut_mul]

private theorem mixedSixteenRowHom_injective (j : Fin 15) :
    Function.Injective (mixedSixteenRowHom j) := by
  intro v w h
  have hindex := mixedSixteenAut_injective h
  have hr : mixedSixteenRowValue j v = mixedSixteenRowValue j w := by
    apply Fin.ext
    have hv := congrArg Fin.val hindex
    change 2 * (mixedSixteenRowValue j v).val = 2 * (mixedSixteenRowValue j w).val at hv
    omega
  exact (by decide +kernel : ∀ (r : Fin 15) (a b : RowDomain r),
    mixedSixteenRowValue r a = mixedSixteenRowValue r b → a = b) j v w hr

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem mixedSixteenImageTable_cover :
    ∀ b : Fin 8 → Bool, b 0 = true → (∃ t, t ≠ 0 ∧ b t = true) →
      (∀ i j, b i = true → b j = true → b (i ^^^ j) = true) →
      ∃ r : Fin 15, ∀ t, b t = true ↔ ∃ v, mixedSixteenRowValue r v = t := by
  decide +kernel

private abbrev mixedSixteenBasisVector (i : Fin 5) : RankFiveMixedBinaryQuotient :=
  Multiplicative.ofAdd (Pi.single i 1)

private theorem mixedSixteenChartRank_le_five : ∀ j : Fin 15, mixedSixteenChartRank j ≤ 5 := by
  decide +kernel

private theorem mixedSixteenRow_basis (j : Fin 15) (hDim : mixedSixteenChartRank j ≤ 5)
    (i : Fin 5) :
    mixedSixteenEvenIndex (mixedSixteenRowValue j (Multiplicative.ofAdd
      (fun k : Fin (mixedSixteenChartRank j) => (Pi.single i (1 : ZMod 2) : Fin 5 → ZMod 2)
        (Fin.castLE hDim k)))) = mixedSixteenChartRow j i := by
  exact (by decide +kernel : ∀ (r : Fin 15) (a : Fin 5),
    mixedSixteenEvenIndex (mixedSixteenRowValue r (Multiplicative.ofAdd
      (fun k : Fin (mixedSixteenChartRank r) => (Pi.single a (1 : ZMod 2) : Fin 5 → ZMod 2)
        (Fin.castLE (mixedSixteenChartRank_le_five r) k)))) = mixedSixteenChartRow r a) j i

private theorem mixedSixteenExtension_range_rep {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P)
    (S : GroupExtension MixedAbelianKernelSixteen P RankFiveMixedBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) :
    ∀ a ∈ S.quotientActionOfCommKernel.range, ∃ i : Fin 8, mixedSixteenEvenAut i = a := by
  rintro _ ⟨q, rfl⟩
  obtain ⟨x, hx⟩ := S.rightHom_surjective q
  obtain ⟨i, hi, hact⟩ := mixed_sixteen_frattini_rank_five_action_indices hp S hS x
  rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx] at hact
  let i' : Fin 8 := ⟨i.val / 2, by omega⟩
  have hindex : mixedSixteenEvenIndex i' = i := Fin.ext (by
    change 2 * (i.val / 2) = i.val
    omega)
  exact ⟨i', (congrArg mixedSixteenAut hindex).trans hact.symm⟩

private theorem mixedSixteenExtension_range_nontrivial {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P)
    (S : GroupExtension MixedAbelianKernelSixteen P RankFiveMixedBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) (hn : ¬ frattini P ≤ center P) :
    ∃ i : Fin 8, i ≠ 0 ∧ mixedSixteenEvenAut i ∈ S.quotientActionOfCommKernel.range := by
  classical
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
  obtain ⟨i, hi⟩ := mixedSixteenExtension_range_rep hp S hS _ hrange
  have hi' : i = 0 := by
    by_contra hne
    exact h i hne (hi.symm ▸ hrange)
  have hact : S.conjAct g = 1 := by
    rw [← hi, hi', mixedSixteenEvenAut_zero]
  have hz := S.inl_conjAct_comm (e := g) (n := z)
  rw [hact, MulAut.one_apply] at hz
  exact (eq_mul_inv_iff_mul_eq.mp hz).symm

private theorem mixedSixteenExtension_chart_coordinates {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P)
    (S : GroupExtension MixedAbelianKernelSixteen P RankFiveMixedBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) (hn : ¬ frattini P ≤ center P) :
    ∃ (j : Fin 15) (w : RankFiveMixedBinaryQuotient ≃* RankFiveMixedBinaryQuotient),
      ∀ i, S.quotientActionOfCommKernel (w (mixedSixteenBasisVector i)) =
        mixedSixteenAut (mixedSixteenChartRow j i) := by
  classical
  let φ := S.quotientActionOfCommKernel
  let b (i : Fin 8) : Bool := decide (mixedSixteenEvenAut i ∈ φ.range)
  have hb0 : b 0 = true := by
    apply decide_eq_true
    rw [mixedSixteenEvenAut_zero]
    exact φ.range.one_mem
  have hb1 : ∃ i, i ≠ 0 ∧ b i = true := by
    obtain ⟨i, hi, hφ⟩ := mixedSixteenExtension_range_nontrivial hp S hS hn
    exact ⟨i, hi, decide_eq_true hφ⟩
  have hbmul (i j : Fin 8) (hi : b i = true) (hj : b j = true) : b (i ^^^ j) = true := by
    apply decide_eq_true
    rw [mixedSixteenEvenAut_mul]
    exact φ.range.mul_mem (of_decide_eq_true hi) (of_decide_eq_true hj)
  obtain ⟨j, hj⟩ := mixedSixteenImageTable_cover b hb0 hb1 hbmul
  have hEq : φ.range = (mixedSixteenRowHom j).range := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, hi⟩ := mixedSixteenExtension_range_rep hp S hS a ha
      obtain ⟨v, hv⟩ := (hj i).mp (decide_eq_true (hi.symm ▸ ha))
      exact ⟨v, (congrArg mixedSixteenEvenAut hv).trans hi⟩
    · rintro ⟨v, rfl⟩
      exact of_decide_eq_true ((hj _).mpr ⟨v, rfl⟩)
  let e := MonoidHom.ofInjective (mixedSixteenRowHom_injective j)
  let k : φ.range ≃* RowDomain j := (MulEquiv.subgroupCongr hEq).trans e.symm
  obtain ⟨hDim, w, hw⟩ := exists_binary_action_coordinates φ k
  refine ⟨j, w, fun i => ?_⟩
  let q := φ.rangeRestrict (w (mixedSixteenBasisVector i))
  have hq : k q = Multiplicative.ofAdd
      (fun l : Fin (mixedSixteenChartRank j) => (Pi.single i (1 : ZMod 2) : Fin 5 → ZMod 2)
        (Fin.castLE hDim l)) :=
    Multiplicative.toAdd.injective (funext (hw (Pi.single i 1)))
  have hback : mixedSixteenRowHom j (k q) = q.val := by
    change mixedSixteenRowHom j (e.symm (MulEquiv.subgroupCongr hEq q)) = _
    exact congrArg Subtype.val (e.apply_symm_apply _)
  calc
    _ = mixedSixteenRowHom j (k q) := hback.symm
    _ = mixedSixteenAut (mixedSixteenChartRow j i) := by
      rw [hq]
      exact congrArg mixedSixteenAut (mixedSixteenRow_basis j hDim i)

/-- A rank-five noncentral mixed abelian Frattini kernel admits one of the
fifteen marked binary action charts. -/
theorem rank_five_mixed_sixteen_action_chart_cover (P : FiniteGrp.{0})
    (hP : Nat.card P = 512) (hr : Group.rank P = 5)
    (hK : Nonempty ((frattini P) ≃* MixedAbelianKernelSixteen)) (hn : ¬ frattini P ≤ center P) :
    ∃ (j : Fin 15)
      (S : GroupExtension MixedAbelianKernelSixteen P RankFiveMixedBinaryQuotient) (x : Fin 5 → P),
      Function.Bijective (elementaryExtensionWord S x) ∧
        ∀ i, S.conjAct (x i) = mixedSixteenAut (mixedSixteenChartRow j i) := by
  obtain ⟨u⟩ := hK
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 9) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* RankFiveMixedBinaryQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 5 → ZMod 2)
    rw [← hr]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hS : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  obtain ⟨j, w, hw⟩ := mixedSixteenExtension_chart_coordinates hp S hS hn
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
