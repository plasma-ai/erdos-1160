module

public import Erdos1160.OrderEightyOneClassThreeSix
import all Erdos1160.OrderEightyOneChart
import all Erdos1160.OrderEightyOneClassThreePresentation
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases

/-!
# Four presentations for the class-three groups of order eighty-one

With the second third-level commutator trivial, multiplying the first
generator by a power of the second preserves both commutator generators.
The first cube correction can then vanish unless the second correction is two.
-/

@[expose] public section

namespace Erdos1160

/-- The four cube-parameter pairs needed for class-three groups of order eighty-one. -/
abbrev orderEightyOneClassThreeFourParameters : Fin 4 → Fin 2 × Fin 3 :=
  ![(0, 0), (0, 1), (0, 2), (1, 2)]

/-- The four presented groups selected by their normalized cube parameters. -/
abbrev OrderEightyOneClassThreeFourModel (i : Fin 4) :=
  OrderEightyOneClassThreeSixModel (orderEightyOneClassThreeFourParameters i)

private def modelIndex (b : Fin 2) (c : Fin 3) : Fin 4 :=
  if c = 0 then 0 else if c = 1 then 1 else if b = 0 then 2 else 3

private def secondExponent (b : Fin 2) (c : Fin 3) : Fin 3 :=
  if b = 0 then 0 else if c = 0 then 2 else if c = 1 then 1 else 0

private theorem shifted_relations : ∀ (b : Fin 2) (c : Fin 3),
    let i := orderEightyOneClassThreeFourParameters (modelIndex b c)
    let x : Fin 3 × Fin 3 × Fin 3 × Fin 3 := (1, secondExponent b c, 0, 0)
    let y : Fin 3 × Fin 3 × Fin 3 × Fin 3 := (0, 1, 0, 0)
    let z : Fin 3 × Fin 3 × Fin 3 × Fin 3 := (0, 0, 1, 0)
    let w : Fin 3 × Fin 3 × Fin 3 × Fin 3 := (0, 0, 0, 1)
    let mul := product 0 (Fin.castLE (by decide) b) c 1 0
    mul (mul x x) x = (0, 0, 0, Fin.castLE (by decide) i.1) ∧
      mul y x = mul (mul x y) z ∧ mul z x = mul (mul x z) w ∧ c = i.2 := by
  decide +kernel

private theorem class_three_four_chart {G : Type*} [Group G] {b : Fin 2} {c : Fin 3}
    {x y z w : G} (h : orderEightyOneChartRel 0 (Fin.castLE (by decide) b) c 1 0 x y z w)
    (hgen : Subgroup.closure (Set.range (![x, y] : Fin 2 → G)) = ⊤) :
    ∃ (i : Fin 4) (x' : G),
      orderEightyOneChartRel 0 (Fin.castLE (by decide) (orderEightyOneClassThreeFourParameters i).1)
        (orderEightyOneClassThreeFourParameters i).2 1 0 x' y z w ∧
      Subgroup.closure (Set.range (![x', y] : Fin 2 → G)) = ⊤ := by
  let e := orderEightyOneWord x y z w
  have hmul (u v : Fin 3 × Fin 3 × Fin 3 × Fin 3) :
      e (product 0 (Fin.castLE (by decide) b) c 1 0 u v) = e u * e v :=
    (word_product h u v).symm
  let t := secondExponent b c
  let x' := x * y ^ (t : ℕ)
  have hx : e (1, secondExponent b c, 0, 0) = x' := by
    simp [e, orderEightyOneWord, x', t]
  have hy : e (0, 1, 0, 0) = y := by simp [e, orderEightyOneWord]
  have hz : e (0, 0, 1, 0) = z := by simp [e, orderEightyOneWord]
  have hw (d : Fin 3) : e (0, 0, 0, d) = w ^ (d : ℕ) := by simp [e, orderEightyOneWord]
  obtain ⟨hx3, hyx, hzx, hc⟩ := shifted_relations b c
  refine ⟨modelIndex b c, x', ⟨h.central, ?_, hc ▸ h.yCube, h.zCube, h.wCube, ?_, ?_, h.zy⟩, ?_⟩
  · simpa only [hmul, hx, hw, Fin.val_zero, pow_zero, one_mul, pow_succ, pow_one] using
      congrArg e hx3
  · simpa only [hmul, hx, hy, hz] using congrArg e hyx
  · simpa only [hmul, hx, hz, hw] using congrArg e hzx
  · let H := Subgroup.closure (Set.range (![x', y] : Fin 2 → G))
    have hx' : x' ∈ H := Subgroup.subset_closure ⟨0, rfl⟩
    have hy' : y ∈ H := Subgroup.subset_closure ⟨1, rfl⟩
    have hxmem : x ∈ H := by
      have he : x = x' * (y ^ (t : ℕ))⁻¹ := by simp [x']
      rw [he]
      exact H.mul_mem hx' (H.inv_mem (H.pow_mem hy' _))
    apply top_unique
    rw [← hgen, Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact hxmem
    · exact hy'

/-- Every class-three group of order eighty-one is isomorphic to a selected model. -/
theorem exists_orderEightyOne_classThree_four_model {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 81) (hnon : ¬ commutator G ≤ Subgroup.center G) :
    ∃ i : Fin 4, Nonempty (G ≃* OrderEightyOneClassThreeFourModel i) := by
  obtain ⟨k, ⟨e⟩⟩ := exists_orderEightyOne_classThree_six_model hG hnon
  let k' := (Fin.castLE (by decide : 2 ≤ 3) k.1, k.2, (0 : Fin 3))
  let R := Set.range (orderEightyOneClassThreeRelators k')
  let p := PresentedGroup.mk R
  let x := p (FreeGroup.of (0 : Fin 2))
  let y := p (FreeGroup.of (1 : Fin 2))
  have hgen : Subgroup.closure (Set.range (![x, y] : Fin 2 → PresentedGroup R)) = ⊤ := by
    apply top_unique
    intro u _
    refine PresentedGroup.generated_by R _ (fun i => ?_) u
    fin_cases i
    · exact Subgroup.subset_closure ⟨0, rfl⟩
    · exact Subgroup.subset_closure ⟨1, rfl⟩
  obtain ⟨i, x', hrel, hgen'⟩ := class_three_four_chart (presented_chart k') hgen
  have hcard : Nat.card (PresentedGroup R) = 81 := (Nat.card_congr e.toEquiv).symm.trans hG
  obtain ⟨π, hπ, hker⟩ := orderEightyOne_classThree_presentation hcard hrel hgen'
  exact ⟨i, ⟨e.trans ((QuotientGroup.quotientKerEquivOfSurjective π hπ).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hker))⟩⟩

/-- info: 'Erdos1160.exists_orderEightyOne_classThree_four_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_orderEightyOne_classThree_four_model

end Erdos1160
