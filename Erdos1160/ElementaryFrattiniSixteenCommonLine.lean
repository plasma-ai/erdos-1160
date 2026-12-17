module

public import Erdos1160.ElementaryFrattiniCommonLine
public import Erdos1160.ElementaryFrattiniSixteenSquares

/-!
# The common line of an elementary order-sixteen Frattini action

Every conjugation deviation has image in the same binary line and
annihilates that line.
-/

@[expose] public section

open GroupExtension Submodule

namespace Erdos1160

private theorem exists_nonzero_elementary_sixteen_deviation
    {a : MulAut ElementaryFrattiniSixteenKernel} (ha : a ≠ 1) :
    ∃ v, elementarySixteenDeviation a v ≠ 0 := by
  by_contra! h
  apply ha
  apply MulEquiv.ext
  intro b
  apply Multiplicative.toAdd.injective
  change (a b).toAdd = b.toAdd
  have hz := h b.toAdd
  change elementarySixteenLinearAction a b.toAdd - b.toAdd = 0 at hz
  rw [elementarySixteenLinearAction_apply] at hz
  exact sub_eq_zero.mp hz

/-- A nontrivial action on an elementary order-sixteen Frattini kernel
has a common image line on which every conjugation deviation vanishes. -/
theorem elementary_frattini_sixteen_quotient_action_line {P Q : Type*}
    [Group P] [Finite P] [CommGroup Q] (hP : IsPGroup 2 P)
    (S : GroupExtension ElementaryFrattiniSixteenKernel P Q)
    (hΦ : S.inl.range = frattini P) (hQ : ∀ q : Q, q ^ 2 = 1)
    (hact : S.quotientActionOfCommKernel ≠ 1) :
    ∃ w : ElementaryFrattiniSixteenSpace, w ≠ 0 ∧ ∀ q : Q,
      LinearMap.range (elementarySixteenDeviation (S.quotientActionOfCommKernel q)) ≤
          span (ZMod 2) {w} ∧
        elementarySixteenDeviation (S.quotientActionOfCommKernel q) w = 0 := by
  obtain ⟨s, hspan, hfix, hdeviation⟩ := elementary_frattini_sixteen_square_data hP S hΦ hQ
  let D (x : P) := elementarySixteenDeviation (S.conjAct x)
  have hprod (x y : P) (v : ElementaryFrattiniSixteenSpace) : D x (D y v) = 0 :=
    elementary_frattini_sixteen_deviation_product_zero S hP hΦ hQ x y v
  have hdim : Module.finrank (ZMod 2) ElementaryFrattiniSixteenSpace = 4 := by
    change Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 4
    simp
  obtain ⟨L, hLrank, hL⟩ := common_line_of_four_dimensional_square_deviations hdim D s
    hspan hprod hfix hdeviation
  have hnontrivial : ∃ q, S.quotientActionOfCommKernel q ≠ 1 := by
    by_contra! h
    exact hact (MonoidHom.ext fun q => h q)
  obtain ⟨q, hq⟩ := hnontrivial
  obtain ⟨x, hx⟩ := S.rightHom_surjective q
  have hxact : S.conjAct x = S.quotientActionOfCommKernel q := by
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx]
  have hxne : S.conjAct x ≠ 1 := by rwa [hxact]
  obtain ⟨v, hv⟩ := exists_nonzero_elementary_sixteen_deviation hxne
  let w := D x v
  have hw : w ≠ 0 := hv
  have hLw : span (ZMod 2) {w} = L := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact (span_singleton_le_iff_mem _ _).mpr (hL x (LinearMap.mem_range_self (D x) v))
    · rw [finrank_span_singleton hw]
      exact hLrank
  refine ⟨w, hw, fun z => ?_⟩
  obtain ⟨y, hy⟩ := S.rightHom_surjective z
  have hyact : S.conjAct y = S.quotientActionOfCommKernel z := by
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hy]
  rw [← hyact, hLw]
  exact ⟨hL y, hprod y x v⟩

end Erdos1160

/-- info: 'Erdos1160.elementary_frattini_sixteen_quotient_action_line' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.elementary_frattini_sixteen_quotient_action_line
