module

public import Erdos1160.BinaryFourPolynomialKernels
public import Erdos1160.BinaryThreeTargetKernelProfiles
public import Erdos1160.HigmanPolynomialKernelCard
public import Erdos1160.HigmanQuadraticConjugacy
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# A Burnside upper bound for the order-128 Higman overlap

Each pair of source and target conjugacy classes contributes the number
of linear intertwiners as an upper bound on its fixed spanning families.
The target profiles reduce these terms to polynomial kernel sizes.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Finset

private theorem card_power_sum_ker_eq_of_intertwines
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {T U : Module.End (ZMod 2) V} (e : V ≃ₗ[ZMod 2] V)
    (he : ∀ x, e (T x) = U (e x)) (ps : Finset ℕ) :
    Nat.card (LinearMap.ker (∑ j ∈ ps, T ^ j)) =
      Nat.card (LinearMap.ker (∑ j ∈ ps, U ^ j)) := by
  have hp (n : ℕ) (x : V) : e ((T ^ n) x) = (U ^ n) (e x) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Module.End.mul_apply, he, ih, pow_succ', Module.End.mul_apply]
  have hsum (x : V) : e ((∑ j ∈ ps, T ^ j) x) = (∑ j ∈ ps, U ^ j) (e x) := by
    simp only [LinearMap.sum_apply, map_sum, hp]
  refine Nat.card_congr (e.toEquiv.subtypeEquiv fun x => ?_)
  change (∑ j ∈ ps, T ^ j) x = 0 ↔ (∑ j ∈ ps, U ^ j) (e x) = 0
  rw [← hsum]
  exact ⟨fun hx => by rw [hx, e.map_zero], fun hx => e.injective (hx.trans e.map_zero.symm)⟩

/-- The size of a binary polynomial kernel in the dual quadratic coordinates. -/
noncomputable def quadraticDualPolynomialKernelCard {d : ℕ}
    (A : AddAut (Fin d → ZMod 2)) (ps : Finset ℕ) : ℕ :=
  Nat.card (LinearMap.ker (∑ j ∈ ps, (quadraticCoordinateEquiv A).toLinearMap.dualMap ^ j))

/-- Source conjugation preserves every dual quadratic polynomial kernel size. -/
theorem quadraticDualPolynomialKernelCard_eq_of_isConj {d : ℕ}
    {A B : AddAut (Fin d → ZMod 2)}
    (h : IsConj (Multiplicative.ofAdd A) (Multiplicative.ofAdd B)) (ps : Finset ℕ) :
    quadraticDualPolynomialKernelCard A ps = quadraticDualPolynomialKernelCard B ps := by
  obtain ⟨C, hC⟩ := h
  let E := quadraticCoordinateEquiv (Multiplicative.toAdd
    (C : Multiplicative (AddAut (Fin d → ZMod 2))))
  have hE : E * quadraticCoordinateEquiv A = quadraticCoordinateEquiv B * E := by
    have hprod := congrArg (quadraticCoordinateAction d) hC.eq
    simp only [map_mul] at hprod
    exact hprod
  have he (x : Idx d → ZMod 2) :
      E ((quadraticCoordinateEquiv A).toLinearMap x) =
        (quadraticCoordinateEquiv B).toLinearMap (E x) :=
    congrArg (fun L => L x) hE
  unfold quadraticDualPolynomialKernelCard
  rw [card_dual_power_sum_ker, card_dual_power_sum_ker]
  exact card_power_sum_ker_eq_of_intertwines E he ps

/-- The sum of the polynomial-kernel bounds for the six target classes. -/
noncomputable def quadraticThreeTargetKernelSum {d : ℕ} (A : AddAut (Fin d → ZMod 2)) : ℕ :=
  ∑ i : Fin 6, binaryThreeClassSize i *
    (∏ j : Fin 3, quadraticDualPolynomialKernelCard A (binaryThreeSeedPowers i j))

private theorem sum_fixed_le_quadraticThreeTargetKernelSum {d : ℕ}
    [Fintype (AddAut BinaryThreeVector)] (A : AddAut (Fin d → ZMod 2)) :
    (∑ B : AddAut BinaryThreeVector, Nat.card (MulAction.fixedBy (SpanningFamily d 3)
      (Multiplicative.ofAdd (A, B)))) ≤ quadraticThreeTargetKernelSum A := by
  unfold quadraticThreeTargetKernelSum
  apply sum_binaryThreeAut_le_of_representatives
  intro i C
  let T := (quadraticCoordinateEquiv A).toLinearMap
  let R := binaryThreeRepresentative i
  let B := R.toAddMonoidHom.toZModLinearMap 2
  let g : BinaryCoordinateChange d 3 := Multiplicative.ofAdd (A, C + R - C)
  have h₁ := card_spanningFixedBy_le_card_intertwiners g
  have h₂ := card_intertwiners_le_of_target_conj T C R
  have h₃ := card_intertwiners_le_dual_power_kernel_product T B (binaryThreeSeed i)
    (binaryThreeSeedWidth i) (binaryThreeSeedPowers i)
    (binaryThreeSeed_powers_span i) (binaryThreeSeed_annihilated i)
  exact h₁.trans (h₂.trans h₃)

/-- The six nontrivial polynomials that occur as target block relations. -/
def threeTargetPolynomial (p : Fin 6) : Finset ℕ :=
  ![{0, 1}, {0, 2}, {0, 1, 2, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}] p

/-- The polynomial-kernel weight obtained from the target class sizes. -/
def threeTargetPolynomialWeight (k : Fin 6 → ℕ) : ℕ :=
  k 0 ^ 3 + 21 * (k 1 * k 0) + 42 * k 2 + 56 * (k 0 * k 3) + 24 * k 4 + 24 * k 5

private theorem quadraticDualPolynomialKernelCard_one {d : ℕ} (A : AddAut (Fin d → ZMod 2)) :
    quadraticDualPolynomialKernelCard A {0} = 1 := by
  unfold quadraticDualPolynomialKernelCard
  rw [sum_singleton, pow_zero, Module.End.one_eq_id, LinearMap.ker_id]
  exact Nat.card_unique

private theorem quadraticThreeTargetKernelSum_eq_weight {d : ℕ} (A : AddAut (Fin d → ZMod 2)) :
    quadraticThreeTargetKernelSum A =
      threeTargetPolynomialWeight (fun p => quadraticDualPolynomialKernelCard A (threeTargetPolynomial p)) := by
  simp [quadraticThreeTargetKernelSum, binaryThreeClassSize,
    binaryThreeSeedPowers, threeTargetPolynomialWeight, threeTargetPolynomial, Fin.sum_univ_succ,
    Fin.prod_univ_succ, quadraticDualPolynomialKernelCard_one]
  ring

open Classical in
/-- The finite source polynomial table bounds the possible order-128 overlap. -/
theorem order128_higman_four_three_classes_le_of_kernel_table
    (nullity : Fin 14 → Fin 6 → ℕ)
    (hcert : ∀ i p, quadraticDualPolynomialKernelCard (binaryFourRepresentative i)
      (threeTargetPolynomial p) ≤ 2 ^ nullity i p)
    (hbudget : (∑ i : Fin 14, binaryFourOrbitSize i *
      threeTargetPolynomialWeight (fun p => 2 ^ nullity i p)) ≤ 2252275200) :
    ((spanning 4 3).image (hclass 4 3)).card ≤ 665 := by
  let : Finite (AddAut BinaryFourSource) := finite_addAut 4
  let : Finite (AddAut BinaryThreeVector) := finite_addAut 3
  let : Fintype (AddAut BinaryFourSource) := Fintype.ofFinite _
  let : Fintype (AddAut BinaryThreeVector) := Fintype.ofFinite _
  let : Fintype (BinaryCoordinateChange 4 3) :=
    inferInstanceAs (Fintype (AddAut BinaryFourSource × AddAut BinaryThreeVector))
  have hBurnside : ((spanning 4 3).image (hclass 4 3)).card * (glCard 4 * glCard 3) ≤
      quadraticSourceFourSum quadraticThreeTargetKernelSum := by
    rw [spanning_classes_mul_glCard_eq_sum_fixedBy, quadraticSourceFourSum]
    change (∑ g : AddAut BinaryFourSource × AddAut BinaryThreeVector,
      Nat.card (MulAction.fixedBy (SpanningFamily 4 3) (Multiplicative.ofAdd g))) ≤ _
    rw [Fintype.sum_prod_type]
    exact sum_le_sum fun A _ => sum_fixed_le_quadraticThreeTargetKernelSum A
  have hsource := binaryFour_sum_le_orbit_bound quadraticThreeTargetKernelSum
    (fun i => threeTargetPolynomialWeight (fun p => 2 ^ nullity i p)) (by
      intro i A ha
      have hconj := ConjAct.mem_orbit_conjAct.mp ha
      have hker (p : Fin 6) :
          quadraticDualPolynomialKernelCard A.toAdd (threeTargetPolynomial p) ≤ 2 ^ nullity i p :=
        (quadraticDualPolynomialKernelCard_eq_of_isConj hconj _).trans_le (hcert i p)
      rw [quadraticThreeTargetKernelSum_eq_weight]
      unfold threeTargetPolynomialWeight
      gcongr <;> exact hker _)
  have h := hBurnside.trans (hsource.trans hbudget)
  rw [show glCard 4 = 20160 by decide +kernel, show glCard 3 = 168 by decide +kernel] at h
  exact Nat.le_of_mul_le_mul_right (h.trans_eq (by decide : 2252275200 = 665 * (20160 * 168)))
    (by decide)

open Classical in
/-- The checked binary kernel table bounds the order-128 rank-four Higman classes by 665. -/
theorem order128_higman_four_three_classes_le :
    ((spanning 4 3).image (hclass 4 3)).card ≤ 665 := by
  apply order128_higman_four_three_classes_le_of_kernel_table binaryFourKernelNullity
  · intro i p
    exact card_binaryFour_representative_dual_polynomial_ker_le i p
  · decide +kernel

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.order128_higman_four_three_classes_le_of_kernel_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.order128_higman_four_three_classes_le_of_kernel_table
