module

public import Erdos1160.OrderNinetySixComparison
public import Erdos1160.OrderThirtyTwoRootMergeData

import all Erdos1160.OrderNinetySixNormalThree
import all Erdos1160.OrderThirtyTwoRootMergeChecks
import Erdos1160.OrderThirtyTwoQuotientRank
import Mathlib.Tactic.FinCases

/-!
# Compressing the marked cover at order 32

The stored maps identify roots from different choices of a central quotient.
Checking the generator columns and words proves multiplicativity on the full
model. The remaining roots bound the marked and unmarked group counts.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem label_product (a : Root) {I : Type} (g : I → Fin 32) (w : List I) :
    label a ((w.map fun j => (label a).symm (g j)).prod) =
      (w.map g).foldr (tableMul a) 0 := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    simp only [List.map_cons, List.prod_cons, List.foldr_cons, ← ih]
    change _ = label a ((label a).symm (g j) * _)
    rw [(label a).symm_apply_apply]

set_option maxRecDepth 10000 in
private theorem merge_sound (a : Root) :
    (hasTrivialMark a ↔ hasTrivialMark (target a)) ∧
      ∃ e : rootModel a ≃* rootModel (target a),
        ∀ x, rootCharacter (target a) (e x) = rootCharacter a x := by
  by_cases h : target a = a
  · rw [h]
    exact ⟨Iff.rfl, MulEquiv.refl _, fun _ => rfl⟩
  have hcheck := valid_merges a.1 a.2
  unfold mergeCheck at hcheck
  rw [ite_eq_right h] at hcheck
  obtain ⟨hzero, hid, hinv, hwords, hmark, hgen⟩ := hcheck
  let b := target a
  let r := row a
  let f := decodeLabel r.permutation
  have hf : Function.Injective f := Function.LeftInverse.injective hinv
  let f' := Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).2 ⟨hf, rfl⟩)
  let e := (label a).trans (f'.trans (label b).symm)
  have he (x : rootModel a) : label b (e x) = f (label a x) :=
    (label b).apply_symm_apply _
  have he1 : e 1 = 1 := (label b).injective ((he 1).trans hid)
  let gen (j : Fin (r.generators.length + 1)) := (label a).symm (generator r j)
  let w (x : rootModel a) := generatorWord r (label a x)
  have hw (x : rootModel a) : ((w x).map gen).prod = x :=
    (label a).injective ((label_product a (generator r) (w x)).trans (hwords (label a x)))
  have hmul (x : rootModel a) (j : Fin (r.generators.length + 1)) :
      e (x * gen j) = e x * e (gen j) := by
    apply (label b).injective
    have hleft : label a (x * gen j) = tableMul a (label a x) (generator r j) := by
      change _ = label a ((label a).symm (label a x) * _)
      rw [(label a).symm_apply_apply]
    have hright : label b (e x * e (gen j)) = tableMul b (label b (e x)) (label b (e (gen j))) := by
      change _ = label b ((label b).symm (label b (e x)) * (label b).symm (label b (e (gen j))))
      rw [(label b).symm_apply_apply, (label b).symm_apply_apply]
    rw [he, hleft, hright, he, he]
    simpa only [gen, Equiv.apply_symm_apply] using hgen (label a x) j
  let e' : rootModel a ≃* rootModel b :=
    { e with map_mul' := map_mul_of_generator_words gen w hw e he1 hmul }
  refine ⟨hzero, e', fun x => ?_⟩
  apply Multiplicative.toAdd.injective
  have hx := hmark (label a x)
  change tableMark b (f (label a x)) = tableMark a (label a x) at hx
  rw [← he x] at hx
  change (rootCharacter b (e' x)).toAdd = (rootCharacter a x).toAdd
  rw [show e' x = e x by rfl]
  simpa only [tableMark, Equiv.symm_apply_apply] using hx

/-- Every marked order-32 group is represented by one of the 195 retained roots. -/
private theorem order_thirty_two_short_marked_cover (G : Type) [Group G] [Finite G]
    (hG : Nat.card G = 32) (χ : G →* CentralTwo) :
    ∃ j : Fin 195, ∃ e : G ≃* rootModel (orderThirtyTwoMergeRep j),
      ∀ x, rootCharacter (orderThirtyTwoMergeRep j) (e x) = χ x := by
  obtain ⟨a, e, he⟩ := order_thirty_two_marked_root_cover G hG χ
  obtain ⟨f, hf⟩ := (merge_sound a).2
  exact ⟨(row a).target, e.trans f, fun x => (hf (e x)).trans (he x)⟩

/-- The compressed marked cover bounds the normal Sylow-three family at order 96. -/
theorem normal_three_ninety_six_classes_le_195 : gWith HasNormalThree 96 ≤ 195 :=
  (normal_three_two_power_classes_le_of_marked_cover (a := 5)
    (fun j => rootModel (orderThirtyTwoMergeRep j)) (fun j => rootCharacter (orderThirtyTwoMergeRep j))
    order_thirty_two_short_marked_cover).trans_eq (Nat.card_fin 195)

private abbrev PlainRoot := {j : Fin 195 // hasTrivialMark (orderThirtyTwoMergeRep j)}

private theorem card_plain_roots : Nat.card PlainRoot = 51 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- The trivial marks give a cover by 51 group models at order 32. -/
theorem g_thirty_two_le_fifty_one : g 32 ≤ 51 := by
  let code (j : PlainRoot) := cls (rootModel (orderThirtyTwoMergeRep j.val))
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 32} ⊆ Set.range code := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨j, ⟨e⟩⟩ := order_thirty_two_unmarked_root_cover G hG
    let a := j.val
    have hzero : hasTrivialMark a := j.property
    obtain ⟨hmark, f, _⟩ := merge_sound a
    exact ⟨⟨(row a).target, hmark.mp hzero⟩, ((cls_eq_iff G _).2 ⟨e.trans f⟩).symm⟩
  calc
    g 32 ≤ (Set.range code).ncard := Set.ncard_le_ncard hcover (Set.finite_range code)
    _ ≤ Nat.card PlainRoot := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 51 := card_plain_roots

/-- The marked and unmarked cover improvements sharpen the full order-96 count. -/
theorem g_ninety_six_le_three_hundred_nine : g 96 ≤ 309 := by
  have h := g_ninety_six_le_sylow_counts
  have hthree := normal_three_ninety_six_classes_le_195
  have htwo := normal_sylow_two_nonnormal_three_ninety_six_classes_le
  have h32 := g_thirty_two_le_fifty_one
  have hhigh := g_thirty_two_rank_ge_four_le_seven
  have hsym := gWith_symmetric_four_kernel_four_le_forty
  omega

end Erdos1160

/-- info: 'Erdos1160.g_ninety_six_le_three_hundred_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_ninety_six_le_three_hundred_nine
