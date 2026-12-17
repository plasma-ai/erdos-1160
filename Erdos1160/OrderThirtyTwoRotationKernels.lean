module

public import Erdos1160.OrderThirtyTwoRootMerge
import all Erdos1160.OrderThirtyTwoRootMerge
import all Erdos1160.OrderThirtyTwoRootMergeChecks
import all Erdos1160.OrderNinetySixNormalThree

/-!
# Order-32 kernels admitting a rotation with two fixed points

Automorphisms preserve the iterated squares that equal one and the
number of square roots of each element. A union of nonidentity fibers
with size two modulo three rules out a rotation with only two fixed
points, one of which is the identity.
-/

@[expose] public section

open CategoryTheory Finset MulAction

namespace Erdos1160

private abbrev MergeRoot := Order32MarkedRootIndex

private theorem label_one (a : MergeRoot) : label a 1 = 0 := rfl

private def labelAction (a : MergeRoot) (α : MulAut (rootModel a)) :
    Equiv.Perm (Fin 32) :=
  (label a).symm.trans (α.toEquiv.trans (label a))

private theorem labelAction_zero (a : MergeRoot) (α : MulAut (rootModel a)) :
    labelAction a α 0 = 0 := by
  change label a (α ((label a).symm 0)) = 0
  rw [← label_one a, Equiv.symm_apply_apply, map_one]

private theorem labelAction_mul (a : MergeRoot) (α : MulAut (rootModel a)) (x y : Fin 32) :
    labelAction a α (tableMul a x y) =
      tableMul a (labelAction a α x) (labelAction a α y) := by
  change label a (α ((label a).symm
    (label a ((label a).symm x * (label a).symm y)))) =
      label a ((label a).symm (label a (α ((label a).symm x))) *
        (label a).symm (label a (α ((label a).symm y))))
  simp only [Equiv.symm_apply_apply, map_mul]

private def repeatedSquare (a : MergeRoot) (x : Fin 32) : ℕ → Fin 32
  | 0 => x
  | k + 1 => tableMul a (repeatedSquare a x k) (repeatedSquare a x k)

private theorem repeatedSquare_labelAction (a : MergeRoot) (α : MulAut (rootModel a)) (x : Fin 32)
    (k : ℕ) :
    repeatedSquare a (labelAction a α x) k = labelAction a α (repeatedSquare a x k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [repeatedSquare, ih, labelAction_mul]

private def rotationColor (a : MergeRoot) (x : Fin 32) : (Fin 5 → Bool) × ℕ :=
  (fun i => decide (repeatedSquare a x i.val = 0),
    (univ.filter fun y : Fin 32 => tableMul a y y = x).card)

private theorem rotationColor_labelAction (a : MergeRoot) (α : MulAut (rootModel a)) (x : Fin 32) :
    rotationColor a (labelAction a α x) = rotationColor a x := by
  let t := labelAction a α
  apply Prod.ext
  · funext i
    change decide (repeatedSquare a (t x) i.val = 0) =
      decide (repeatedSquare a x i.val = 0)
    rw [show repeatedSquare a (t x) i.val = t (repeatedSquare a x i.val) from
      repeatedSquare_labelAction a α x i.val]
    have h : t (repeatedSquare a x i.val) = 0 ↔ repeatedSquare a x i.val = 0 := by
      have hz : t 0 = 0 := labelAction_zero a α
      exact ⟨fun he => t.injective (he.trans hz.symm), fun he => (congrArg t he).trans hz⟩
    simp only [h]
  · have hcard (z : Fin 32) :
        Fintype.card {y : Fin 32 // tableMul a y y = z} =
          (univ.filter fun y : Fin 32 => tableMul a y y = z).card :=
      Fintype.card_of_subtype _ (by simp)
    change (univ.filter fun y : Fin 32 => tableMul a y y = t x).card =
      (univ.filter fun y : Fin 32 => tableMul a y y = x).card
    rw [← hcard, ← hcard]
    symm
    apply Fintype.card_congr (t.subtypeEquiv ?_)
    intro y
    rw [← labelAction_mul a α]
    exact t.injective.eq_iff.symm

private def rotationObstructionSet (a : MergeRoot) (u v x : Fin 32) : Prop :=
  x ≠ 0 ∧ (rotationColor a x = rotationColor a u ∨ rotationColor a x = rotationColor a v)

private instance rotationObstructionSetDecidable (a : MergeRoot) (u v x : Fin 32) :
    Decidable (rotationObstructionSet a u v x) := by
  unfold rotationObstructionSet
  infer_instance

private theorem no_rotation_of_obstruction (a : MergeRoot) (u v : Fin 32)
    (hcount : (univ.filter (rotationObstructionSet a u v)).card % 3 = 2)
    (α : MulAut (rootModel a)) (hα : orderOf α = 3)
    (hfixed : Nat.card {x : rootModel a // α x = x} = 2) : False := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let A := Subgroup.zpowers α
  let X := {x : Fin 32 // rotationObstructionSet a u v x}
  have hA : IsPGroup 3 A := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_zpowers, hα, pow_one])
  have hstable (b : MulAut (rootModel a)) (x : X) :
      rotationObstructionSet a u v (labelAction a b x.val) := by
    unfold rotationObstructionSet at *
    refine ⟨fun he => x.property.1 ((labelAction a b).injective
      (he.trans (labelAction_zero a b).symm)), ?_⟩
    rw [rotationColor_labelAction]
    exact x.property.2
  let : MulAction A X :=
    { smul := fun b x => ⟨labelAction a b.val x.val, hstable b.val x⟩
      one_smul := fun x => Subtype.ext (by
        change label a ((1 : MulAut (rootModel a)) ((label a).symm x.val)) = x.val
        simp)
      mul_smul := fun b c x => Subtype.ext (by
        change label a ((b.val * c.val) ((label a).symm x.val)) =
          label a (b.val ((label a).symm (label a (c.val ((label a).symm x.val)))))
        simp only [Equiv.symm_apply_apply, MulAut.mul_apply]) }
  let F := {x : rootModel a // α x = x}
  let lift (x : fixedPoints A X) : F :=
    ⟨(label a).symm x.val.val, by
      apply (label a).injective
      have h := congrArg Subtype.val (x.property ⟨α, Subgroup.mem_zpowers α⟩)
      change label a (α ((label a).symm x.val.val)) = x.val.val at h
      simpa only [Equiv.apply_symm_apply] using h⟩
  let f : fixedPoints A X ⊕ Unit → F :=
    Sum.elim lift (fun _ => ⟨1, map_one α⟩)
  have hι : Function.Injective f := by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        exact congrArg Sum.inl
          (Subtype.ext (Subtype.ext ((label a).symm.injective (congrArg Subtype.val h))))
      | inr y =>
        have hz : x.val.val = 0 := by
          have he := congrArg (fun z : F => label a z.val) h
          simpa only [f, lift, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply, label_one] using he
        exact (x.val.property.1 hz).elim
    | inr x =>
      cases y with
      | inl y =>
        have hz : y.val.val = 0 := by
          have he := congrArg (fun z : F => label a z.val) h.symm
          simpa only [f, lift, Sum.elim_inl, Sum.elim_inr, Equiv.apply_symm_apply, label_one] using he
        exact (y.val.property.1 hz).elim
      | inr y => exact congrArg Sum.inr (Subsingleton.elim _ _)
  have hfixed' := Nat.card_le_card_of_injective f hι
  change Nat.card (fixedPoints A X ⊕ Unit) ≤
    Nat.card {x : rootModel a // α x = x} at hfixed'
  have hunit : Nat.card Unit = 1 := Nat.card_unique
  rw [Nat.card_sum, hunit, hfixed] at hfixed'
  have hmod := hA.card_modEq_card_fixedPoints X
  change Nat.card X % 3 = Nat.card (fixedPoints A X) % 3 at hmod
  have hX : Nat.card X = (univ.filter (rotationObstructionSet a u v)).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (by simp)
  rw [hX, hcount] at hmod
  omega

/-- Six candidate kernels of generator rank at most three. -/
def orderThirtyTwoLowRotationKernelIndices : Finset (Fin 195) :=
  {37, 52, 66, 112, 165, 177}

/-- Three further candidates for a rotation with two fixed points. -/
def orderThirtyTwoHighRotationKernelIndices : Finset (Fin 195) :=
  {92, 103, 109}

private def excludedRows : Array (Fin 195 × Fin 32 × Fin 32) := #[
  (0, 2, 0), (3, 4, 0), (6, 4, 0), (9, 2, 0), (12, 1, 2),
  (15, 8, 0), (18, 2, 0), (20, 4, 0), (23, 1, 0), (29, 2, 0),
  (33, 12, 0), (40, 2, 0), (44, 2, 0), (48, 2, 0), (57, 4, 0),
  (60, 2, 0), (63, 4, 0), (68, 2, 0), (71, 1, 0), (75, 1, 0),
  (79, 1, 0), (82, 1, 0), (86, 1, 2), (89, 4, 0), (94, 4, 0),
  (98, 1, 0), (106, 1, 0), (116, 8, 0), (122, 1, 0), (128, 1, 0),
  (134, 2, 0), (138, 1, 0), (144, 2, 0), (150, 2, 0), (155, 2, 0),
  (159, 3, 0), (168, 1, 0), (173, 8, 0), (181, 8, 0), (185, 1, 0),
  (189, 1, 0), (192, 1, 0)
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem excluded_rows_obstruct (i : Fin excludedRows.size) :
    let r := excludedRows[i.val]
    (univ.filter (rotationObstructionSet (orderThirtyTwoMergeRep r.1) r.2.1 r.2.2)).card % 3 = 2 := by
  revert i
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem plain_root_exhaustion (j : Fin 195) :
    hasTrivialMark (orderThirtyTwoMergeRep j) →
      j ∈ orderThirtyTwoLowRotationKernelIndices ∪ orderThirtyTwoHighRotationKernelIndices ∨
        ∃ i : Fin excludedRows.size, (excludedRows[i.val]).1 = j := by
  revert j
  decide +kernel

/-- The group of order 32 at a retained root of the merged table. -/
def orderThirtyTwoRotationKernel (j : Fin 195) : FiniteGrp.{0} :=
  let r := orderThirtyTwoMergeRep j
  FiniteGrp.of (OrderThirtyTwoStateModel (order32OrbitRepresentative r.1 r.2))

/-- Any order-32 group admitting a rotation with exactly two fixed points
is isomorphic to one of the nine indicated table models. -/
theorem order_thirty_two_two_fixed_rotation_kernel_cover (G : FiniteGrp.{0})
    (hG : Nat.card G = 32) (α : MulAut G) (hα : orderOf α = 3)
    (hfixed : Nat.card {x : G // α x = x} = 2) :
    ∃ j ∈ orderThirtyTwoLowRotationKernelIndices ∪ orderThirtyTwoHighRotationKernelIndices,
      Nonempty (G ≃* orderThirtyTwoRotationKernel j) := by
  obtain ⟨r, ⟨e⟩⟩ := order_thirty_two_unmarked_root_cover G hG
  obtain ⟨hmark, ⟨u, _⟩⟩ := merge_sound r.val
  let j := (row r.val).target
  let v : G ≃* orderThirtyTwoRotationKernel j := e.trans u
  have hj : hasTrivialMark (orderThirtyTwoMergeRep j) := hmark.mp r.property
  rcases plain_root_exhaustion j hj with h | ⟨i, hi⟩
  · exact ⟨j, h, ⟨v⟩⟩
  · let β := MulAut.congr v α
    have hβ : orderOf β = 3 :=
      (orderOf_injective (MulAut.congr v).toMonoidHom (MulAut.congr v).injective α).trans hα
    have hfixedβ : Nat.card {x : orderThirtyTwoRotationKernel j // β x = x} = 2 := by
      rw [← hfixed]
      symm
      apply Nat.card_congr (v.toEquiv.subtypeEquiv ?_)
      intro x
      change α x = x ↔ v (α (v.symm (v x))) = v x
      rw [v.symm_apply_apply, v.injective.eq_iff]
    have hob := excluded_rows_obstruct i
    dsimp only at hob
    rw [hi] at hob
    exact (no_rotation_of_obstruction (orderThirtyTwoMergeRep j) _ _ hob β hβ hfixedβ).elim

private def lowGeneratorData : Fin 6 → Fin 195 × (Fin 3 → Fin 32) × Array ℕ :=
  ![
  (37, ![1, 4, 12], #[0, 1, 2, 3, 33, 130, 515, 2052, 4772, 19077, 76294, 305159, 65, 258, 1027, 4100,
    162, 643, 2564, 10245, 675, 2692, 10757, 43014, 290, 1155, 4612, 18437, 1187, 4740, 18949, 75782]),
  (52, ![8, 1, 4], #[0, 33, 162, 675, 65, 290, 1187, 4772, 1, 130, 643, 2692, 258, 1155, 4740, 19077,
    2, 515, 2564, 10757, 1027, 194, 803, 3236, 3, 2052, 10245, 43014, 4100, 771, 3204, 12933]),
  (66, ![1, 4, 0], #[0, 1, 2, 3, 33, 130, 515, 2052, 162, 643, 2564, 10245, 675, 34, 131, 516,
    34822, 547, 2180, 8709, 165895, 2596, 10373, 41478, 690184, 10789, 43142, 172551, 2053, 2692, 10757, 43014]),
  (112, ![2, 4, 1], #[0, 65, 1, 66, 33, 194, 130, 1155, 2, 1027, 3, 258, 515, 290, 34, 771,
    2180, 12805, 8709, 3204, 131, 4612, 516, 291, 4900, 803, 547, 804, 1219, 3076, 2052, 195]),
  (165, ![2, 5, 1], #[0, 65, 1, 66, 194, 33, 771, 2692, 2, 1027, 3, 258, 3076, 675, 579, 130,
    2564, 18949, 10245, 4740, 4612, 10757, 291, 2052, 162, 1187, 643, 1188, 290, 515, 1155, 4676]),
  (177, ![1, 7, 2], #[0, 1, 65, 258, 579, 290, 2052, 33, 2, 3, 1027, 66, 1155, 4612, 130, 515,
    2180, 1091, 259, 1028, 1059, 194, 34, 131, 4356, 547, 4101, 4100, 771, 3076, 516, 1219])
  ]

private def lowGeneratorWord (i : Fin 6) (x : Fin 32) : List (Fin 3) :=
  let w := ((lowGeneratorData i).2.2[x.val]?).getD 0
  (List.range (w % 32)).map fun j => Fin.ofNat 3 ((w >>> (5 + 2 * j)) % 4)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem low_generator_words_cover (i : Fin 6) (x : Fin 32) :
    let row := lowGeneratorData i
    let a := orderThirtyTwoMergeRep row.1
    ((lowGeneratorWord i x).map row.2.1).foldr (tableMul a) 0 = x := by
  revert i x
  decide +kernel

private theorem low_generator_data_exhausts (j : Fin 195) :
    j ∈ orderThirtyTwoLowRotationKernelIndices →
      ∃ i : Fin 6, (lowGeneratorData i).1 = j := by
  revert j
  decide +kernel

/-- The six indicated kernels each have a checked word chart on three
generators, allowing a redundant generator. -/
theorem order_thirty_two_low_rotation_kernel_rank_le_three (j : Fin 195)
    (hj : j ∈ orderThirtyTwoLowRotationKernelIndices) :
    Group.rank (orderThirtyTwoRotationKernel j) ≤ 3 := by
  obtain ⟨i, hi⟩ := low_generator_data_exhausts j hj
  subst j
  let row := lowGeneratorData i
  let a := orderThirtyTwoMergeRep row.1
  let g (j : Fin 3) : rootModel a := (label a).symm (row.2.1 j)
  let w (x : rootModel a) := lowGeneratorWord i (label a x)
  have hw (x : rootModel a) : ((w x).map g).prod = x :=
    (label a).injective ((label_product a row.2.1 (w x)).trans
      (low_generator_words_cover i (label a x)))
  exact group_rank_le_of_generator_words 3 g w hw

end Erdos1160

/-- info: 'Erdos1160.order_thirty_two_two_fixed_rotation_kernel_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_thirty_two_two_fixed_rotation_kernel_cover

/-- info: 'Erdos1160.order_thirty_two_low_rotation_kernel_rank_le_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_thirty_two_low_rotation_kernel_rank_le_three
