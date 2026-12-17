module

public import Erdos1160.CentralTwoGeneratorColumns
import all Erdos1160.CentralTwoCoordinates
import all Erdos1160.GroupExtensionCount

/-!
# Binary central extensions with chosen generator lifts

Evaluating quotient words in the specified lifts gives coordinates that
preserve both the quotient projection and the marked generators.
-/

@[expose] public section

namespace Erdos1160.CentralTwoGeneratorWords

variable {Q I : Type*} [Group Q]

/-- A central binary extension admits normalized coordinates realizing any
specified lifts of the marked generators. -/
theorem exists_normalized_coordinates_of_chosen_lifts
    (w : CentralTwoGeneratorWords Q I) {H : Type*} [gH : Group H]
    (S : GroupExtension CentralTwo H Q) (hc : S.inl.range ≤ Subgroup.center H)
    (L : I → H) (hL : ∀ i, S.rightHom (L i) = w.generator i) :
    ∃ (c : Q → Q → ZMod 2) (h : IsCentralTwoCocycle c), w.ColumnsNormalized c ∧
      ∃ e : @MulEquiv (Q × ZMod 2) H (centralTwoGroup c h).toMul gH.toMul,
        (∀ x, S.rightHom (e x) = x.1) ∧ ∀ i, e (w.generator i, 0) = L i := by
  let s : S.Section :=
    { toFun := fun q => ((w.word q).map L).prod
      rightInverse_rightHom := by
        intro q
        change S.rightHom (((w.word q).map L).prod) = q
        rw [map_list_prod, List.map_map, show S.rightHom ∘ L = w.generator from funext hL]
        exact w.prod_word q }
  have hs : s 1 = 1 := by
    change ((w.word 1).map L).prod = 1
    rw [w.word_one, List.map_nil, List.prod_nil]
  let c (q r : Q) := (s.factorSet q r).toAdd
  let e : Q × ZMod 2 ≃ H :=
    ((Equiv.prodComm Q (ZMod 2)).trans
      (Multiplicative.ofAdd.prodCongr (Equiv.refl Q))).trans s.coordinateEquiv
  have hmul (x y : Q × ZMod 2) : e (centralTwoProduct c x y) = e x * e y := by
    have h := s.coordinateEquiv_mul (Multiplicative.ofAdd x.2) (Multiplicative.ofAdd y.2) x.1 y.1
    rw [central_conjAct_eq_one S hc, MulAut.one_apply] at h
    exact h
  have hleft (q : Q) : c 1 q = 0 := congrArg Multiplicative.toAdd
    (s.factorSet_one_left hs q)
  have hright (q : Q) : c q 1 = 0 := congrArg Multiplicative.toAdd
    (s.factorSet_one_right hs q)
  have hassoc (a b d : Q) : c a b + c (a * b) d = c b d + c a (b * d) := by
    have hh := congrArg Prod.snd (e.injective (show
      e (centralTwoProduct c (centralTwoProduct c (a, 0) (b, 0)) (d, 0)) =
        e (centralTwoProduct c (a, 0) (centralTwoProduct c (b, 0) (d, 0))) by
      simp only [hmul, mul_assoc]))
    simpa only [centralTwoProduct, zero_add, add_zero] using hh
  let h : IsCentralTwoCocycle c := ⟨hassoc, hleft, hright⟩
  let f : @MulEquiv (Q × ZMod 2) H (centralTwoGroup c h).toMul gH.toMul :=
    @MulEquiv.mk (Q × ZMod 2) H (centralTwoGroup c h).toMul gH.toMul e hmul
  refine ⟨c, h, ?_, f, ?_, ?_⟩
  · intro a i hedge
    have he : s (a * w.generator i) = s a * s (w.generator i) := by
      change ((w.word (a * w.generator i)).map L).prod =
        ((w.word a).map L).prod * ((w.word (w.generator i)).map L).prod
      rw [hedge, w.word_generator, List.map_append, List.prod_append]
    have hz : s.factorSet a (w.generator i) = 1 := by
      apply S.inl_injective
      rw [GroupExtension.Section.inl_factorSet, he, mul_inv_cancel, map_one]
    exact congrArg Multiplicative.toAdd hz
  · intro x
    change S.rightHom (S.inl (Multiplicative.ofAdd x.2) * s x.1) = x.1
    rw [map_mul, S.rightHom_inl, one_mul, GroupExtension.Section.rightHom_section]
  · intro i
    change S.inl 1 * ((w.word (w.generator i)).map L).prod = L i
    rw [map_one, one_mul, w.word_generator, List.map_singleton, List.prod_singleton]

end Erdos1160.CentralTwoGeneratorWords

/-- info: 'Erdos1160.CentralTwoGeneratorWords.exists_normalized_coordinates_of_chosen_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CentralTwoGeneratorWords.exists_normalized_coordinates_of_chosen_lifts
