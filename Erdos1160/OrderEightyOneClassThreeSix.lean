module

public import Erdos1160.OrderEightyOneClassThree
import all Erdos1160.OrderEightyOneChart
import all Erdos1160.OrderEightyOneClassThreePresentation
import Erdos1160.ClassThreeRawMove
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FinCases

/-!
# Six presentations for the class-three groups of order eighty-one

Replacing the second generator by a first-generator power times itself makes
it commute with the second commutator. Replacing the first generator by its
square when needed changes its cube coefficient from two to one.
-/

@[expose] public section

namespace Erdos1160

private abbrev ChartCoordinates := Fin 3 × Fin 3 × Fin 3 × Fin 3

private def firstExponent (b : Fin 3) : Fin 3 := if b = 2 then 2 else 1

private def secondShift (q : Fin 3) : Fin 3 := residue (3 - (q : ℕ))

private def firstCubeIndex (b : Fin 3) : Fin 2 := if b = 0 then 0 else 1

private def firstCoordinate (b : Fin 3) : ChartCoordinates := (firstExponent b, 0, 0, 0)

private def secondCoordinate (q : Fin 3) : ChartCoordinates := (secondShift q, 1, 0, 0)

private def thirdCoordinate (b : Fin 3) : ChartCoordinates :=
  (0, 0, firstExponent b, residue (triangular (firstExponent b : ℕ)))

private def coordinatePower (b c q : Fin 3) (u : ChartCoordinates) :
    ℕ → ChartCoordinates
  | 0 => (0, 0, 0, 0)
  | n + 1 => product 0 b c 1 q (coordinatePower b c q u n) u

private def secondCubeIndex (b c q : Fin 3) : Fin 3 :=
  (coordinatePower b c q (secondCoordinate q) 3).2.2.2

private theorem normalized_relations : ∀ b c q : Fin 3,
    let x := firstCoordinate b
    let y := secondCoordinate q
    let z := thirdCoordinate b
    let w : ChartCoordinates := (0, 0, 0, 1)
    let mul := product 0 b c 1 q
    coordinatePower b c q x 3 = (0, 0, 0, Fin.castLE (by decide) (firstCubeIndex b)) ∧
    coordinatePower b c q y 3 = (0, 0, 0, secondCubeIndex b c q) ∧
    coordinatePower b c q z 3 = (0, 0, 0, 0) ∧
    mul y x = mul (mul x y) z ∧ mul z x = mul (mul x z) w ∧ mul z y = mul y z := by
  decide +kernel

private theorem closure_pair_pow_mul_eq_top {G : Type*} [Group G] {x y z w : G} {b : ℕ} {r s : Fin 3}
    (hr : r ≠ 0) (hgen : Subgroup.closure (Set.range (![x, y] : Fin 2 → G)) = ⊤)
    (hx3 : x ^ 3 = w ^ b)
    (hxy : (x ^ (s : ℕ) * y) * x ^ (r : ℕ) = x ^ (r : ℕ) * (x ^ (s : ℕ) * y) * z)
    (hzx : z * x ^ (r : ℕ) = x ^ (r : ℕ) * z * w) :
    Subgroup.closure (Set.range (![x ^ (r : ℕ), x ^ (s : ℕ) * y] : Fin 2 → G)) = ⊤ := by
  let x' := x ^ (r : ℕ)
  let y' := x ^ (s : ℕ) * y
  let H := Subgroup.closure (Set.range (![x', y'] : Fin 2 → G))
  change y' * x' = x' * y' * z at hxy
  change z * x' = x' * z * w at hzx
  change H = ⊤
  have hx' : x' ∈ H := Subgroup.subset_closure ⟨0, rfl⟩
  have hy' : y' ∈ H := Subgroup.subset_closure ⟨1, rfl⟩
  have hz : z ∈ H := by
    have he : z = (x' * y')⁻¹ * (y' * x') := by rw [hxy, inv_mul_cancel_left]
    rw [he]
    exact H.mul_mem (H.inv_mem (H.mul_mem hx' hy')) (H.mul_mem hy' hx')
  have hw : w ∈ H := by
    have he : w = (x' * z)⁻¹ * (z * x') := by rw [hzx, inv_mul_cancel_left]
    rw [he]
    exact H.mul_mem (H.inv_mem (H.mul_mem hx' hz)) (H.mul_mem hz hx')
  have hx3mem : x ^ 3 ∈ H := by rw [hx3]; exact H.pow_mem hw b
  have hr' : (r : ℕ) = 1 ∨ (r : ℕ) = 2 := by
    have hr0 : (r : ℕ) ≠ 0 := fun h => hr (Fin.ext h)
    have := r.isLt
    omega
  have hx : x ∈ H := by
    rcases hr' with h | h
    · simpa only [x', h, pow_one] using hx'
    · have hx2 : x ^ 2 ∈ H := by simpa only [x', h] using hx'
      have he : x ^ 3 * (x ^ 2)⁻¹ = x := by
        rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one, mul_inv_cancel_right]
      exact he ▸ H.mul_mem hx3mem (H.inv_mem hx2)
  have hy : y ∈ H := by
    have he : y = (x ^ (s : ℕ))⁻¹ * y' := by
      rw [show y' = x ^ (s : ℕ) * y from rfl, inv_mul_cancel_left]
    rw [he]
    exact H.mul_mem (H.inv_mem (H.pow_mem hx _)) hy'
  apply top_unique
  rw [← hgen, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hx
  · exact hy

private theorem class_three_six_chart {G : Type*} [Group G] {b c q : Fin 3}
    {x y z w : G} (h : orderEightyOneChartRel 0 b c 1 q x y z w)
    (hgen : Subgroup.closure (Set.range (![x, y] : Fin 2 → G)) = ⊤) :
    ∃ (i : Fin 2 × Fin 3) (x' y' z' : G),
      orderEightyOneChartRel 0 (Fin.castLE (by decide) i.1) i.2 1 0 x' y' z' w ∧
      Subgroup.closure (Set.range (![x', y'] : Fin 2 → G)) = ⊤ := by
  let e := orderEightyOneWord x y z w
  have hmul (u v : ChartCoordinates) : e (product 0 b c 1 q u v) = e u * e v :=
    (word_product h u v).symm
  have hpow (u : ChartCoordinates) (n : ℕ) :
      e (coordinatePower b c q u n) = e u ^ n := by
    induction n with
    | zero => simp [coordinatePower, e, orderEightyOneWord]
    | succ n ih => rw [coordinatePower, hmul, ih, pow_succ]
  have hw (l : Fin 3) : e (0, 0, 0, l) = w ^ (l : ℕ) := by
    simp [e, orderEightyOneWord]
  have hx : e (firstCoordinate b) = x ^ (firstExponent b : ℕ) := by
    simp [e, firstCoordinate, orderEightyOneWord]
  have hy : e (secondCoordinate q) = x ^ (secondShift q : ℕ) * y := by
    simp [e, secondCoordinate, orderEightyOneWord]
  obtain ⟨hx3, hy3, hz3, hyx, hzx, hzy⟩ := normalized_relations b c q
  let x' := x ^ (firstExponent b : ℕ)
  let y' := x ^ (secondShift q : ℕ) * y
  let z' := e (thirdCoordinate b)
  have hyx' : y' * x' = x' * y' * z' := by
    simpa only [hmul, hx, hy] using congrArg e hyx
  have hzx' : z' * x' = x' * z' * w := by
    simpa only [hmul, hx, hw, Fin.val_one, pow_one] using congrArg e hzx
  refine ⟨(firstCubeIndex b, secondCubeIndex b c q), x', y', z', ?_, ?_⟩
  · refine ⟨h.central, ?_, ?_, ?_, h.wCube, hyx', ?_, ?_⟩
    · simpa only [hpow, hx, hw, Fin.val_zero, pow_zero, one_mul] using congrArg e hx3
    · simpa only [hpow, hy, hw] using congrArg e hy3
    · simpa only [hpow, hw, Fin.val_zero, pow_zero] using congrArg e hz3
    · simpa only [Fin.val_one, pow_one] using hzx'
    · simpa only [hmul, hy, Fin.val_zero, pow_zero, mul_one] using congrArg e hzy
  · exact closure_pair_pow_mul_eq_top (by simp [firstExponent]; split <;> decide) hgen
      (by simpa only [Fin.val_zero, pow_zero, one_mul] using h.xCube) hyx' hzx'

/-- The six normalized presentations for the class-three groups of order eighty-one. -/
abbrev OrderEightyOneClassThreeSixModel (i : Fin 2 × Fin 3) :=
  OrderEightyOneClassThreeModel (Fin.castLE (by decide) i.1, i.2, 0)

/-- Every order-eighty-one group with noncentral commutator subgroup is isomorphic
to one of the six normalized presented groups. -/
theorem exists_orderEightyOne_classThree_six_model {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 81) (hnon : ¬ commutator G ≤ Subgroup.center G) :
    ∃ i : Fin 2 × Fin 3, Nonempty (G ≃* OrderEightyOneClassThreeSixModel i) := by
  obtain ⟨k, ⟨e⟩⟩ := exists_orderEightyOne_classThree_model hG hnon
  let R := Set.range (orderEightyOneClassThreeRelators k)
  let p := PresentedGroup.mk R
  let x := p (FreeGroup.of (0 : Fin 2))
  let y := p (FreeGroup.of (1 : Fin 2))
  have hgen : Subgroup.closure (Set.range (![x, y] : Fin 2 → PresentedGroup R)) = ⊤ := by
    apply top_unique
    intro t _
    refine PresentedGroup.generated_by R _ (fun i => ?_) t
    fin_cases i
    · exact Subgroup.subset_closure ⟨0, rfl⟩
    · exact Subgroup.subset_closure ⟨1, rfl⟩
  obtain ⟨i, x', y', z', hrel, hgen'⟩ := class_three_six_chart (presented_chart k) hgen
  have hcard : Nat.card (PresentedGroup R) = 81 := (Nat.card_congr e.toEquiv).symm.trans hG
  obtain ⟨π, hπ, hker⟩ := orderEightyOne_classThree_presentation hcard hrel hgen'
  exact ⟨i, ⟨e.trans ((QuotientGroup.quotientKerEquivOfSurjective π hπ).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hker))⟩⟩

/-- info: 'Erdos1160.exists_orderEightyOne_classThree_six_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_orderEightyOne_classThree_six_model

end Erdos1160
