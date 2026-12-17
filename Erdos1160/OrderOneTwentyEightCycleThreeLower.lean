module

public import Erdos1160.BinaryCycleThreeOrbitCount
public import Erdos1160.HigmanQuadraticInvolutionLower
public import Erdos1160.HigmanQuadraticKernelConjugacy
public import Erdos1160.HigmanSpanningCount
public import Erdos1160.OrderOneTwentyEightBurnsideLower
public import Erdos1160.QuadraticCycleThreeKernels

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160.Higman

private abbrev SourceAut := AddAut (Fin 4 → ZMod 2)

private def conjugateTo (s : Equiv.Perm (Fin 4)) (A : SourceAut) : Prop :=
  IsConj (Multiplicative.ofAdd A) (Multiplicative.ofAdd (binaryPermAut s))

private theorem card_conjugateTo (s : Equiv.Perm (Fin 4)) :
    Nat.card {A // conjugateTo s A} = Nat.card (binaryPermOrbit s) := by
  let e : SourceAut ≃ Multiplicative SourceAut :=
    ⟨Multiplicative.ofAdd, Multiplicative.toAdd, fun _ => rfl, fun _ => rfl⟩
  exact Nat.card_congr (e.subtypeEquiv fun A => (ConjAct.mem_orbit_conjAct).symm)

private theorem swap_sq {s : Equiv.Perm (Fin 4)} (hs : Function.Involutive s) :
    Multiplicative.ofAdd (binaryPermAut s) ^ 2 = 1 := by
  rw [pow_two]
  change binaryPermAut s + binaryPermAut s = 0
  apply AddEquiv.ext
  intro x
  funext i
  change x (s (s i)) = x i
  rw [hs i]

private theorem swapOne_sq :
    Multiplicative.ofAdd (binaryPermAut binarySwapOne) ^ 2 = 1 :=
  swap_sq (by
    unfold Function.Involutive
    decide +kernel)

private theorem swapTwo_sq :
    Multiplicative.ofAdd (binaryPermAut binarySwapTwo) ^ 2 = 1 :=
  swap_sq (by
    unfold Function.Involutive
    decide +kernel)

private theorem conjugateTo_cycle_ne_one {A : SourceAut} (h : conjugateTo binaryCycleThreeFour A) :
    Multiplicative.ofAdd A ≠ 1 := by
  intro he
  change IsConj (Multiplicative.ofAdd A) _ at h
  rw [he] at h
  exact binaryPermAut_cycleThreeFour_ne_one (isConj_one_right.mp h)

private theorem not_conjugateTo_swap_and_cycle
    {A : SourceAut} {s : Equiv.Perm (Fin 4)}
    (hs : Multiplicative.ofAdd (binaryPermAut s) ^ 2 = 1)
    (h : conjugateTo s A) (h' : conjugateTo binaryCycleThreeFour A) : False := by
  have h₂ := (show IsConj _ _ from h).pow 2
  have h₃ := (show IsConj _ _ from h').pow 3
  rw [hs] at h₂
  rw [binaryPermAut_cycleThreeFour_pow_three] at h₃
  have he₂ := isConj_one_left.mp h₂
  have he₃ := isConj_one_left.mp h₃
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_succ, he₂, one_mul] at he₃
  exact conjugateTo_cycle_ne_one h' he₃

private theorem displacement_rank_refl :
    Module.finrank (ZMod 2) ((quadraticCoordinateEquiv (AddEquiv.refl (Fin 4 → ZMod 2))).toLinearMap -
      LinearMap.id).range = 0 := by
  rw [(quadraticCoordinateEquiv_eq_one_iff _).mpr rfl]
  change Module.finrank (ZMod 2) ((LinearMap.id : (Idx 4 → ZMod 2) →ₗ[ZMod 2] (Idx 4 → ZMod 2)) -
    LinearMap.id).range = 0
  rw [sub_self, LinearMap.range_zero, finrank_bot]

private theorem identity_count : 6347715 ≤ Nat.card (InvariantQuadraticKernel 4 3 (AddEquiv.refl _)) := by
  classical
  have h := card_identity_invariant_quadratic_kernel_mul 4 3
  have hspan : #(spanning 4 3) = 1066416120 := by
    rw [card_spanning_eq_prod 4 3 (by decide)]
    decide +kernel
  rw [show glCard 3 = 168 by decide +kernel, hspan] at h
  omega

private theorem swapOne_count (A : SourceAut) (h : conjugateTo binarySwapOne A) :
    25923 ≤ Nat.card (InvariantQuadraticKernel 4 3 A) := by
  rw [card_invariantQuadraticKernel_eq_of_isConj 3 h]
  exact rankThree_involution_25923_le_invariantQuadraticKernel _
    (LinearMap.range_le_ker_iff.mpr (quadratic_displacement_comp_self_eq_zero swapOne_sq))
    quadratic_rank_binarySwapOne

private theorem swapTwo_count (A : SourceAut) (h : conjugateTo binarySwapTwo A) :
    8835 ≤ Nat.card (InvariantQuadraticKernel 4 3 A) := by
  rw [card_invariantQuadraticKernel_eq_of_isConj 3 h]
  exact rankFour_involution_8835_le_invariantQuadraticKernel _
    (LinearMap.range_le_ker_iff.mpr (quadratic_displacement_comp_self_eq_zero swapTwo_sq))
    quadratic_rank_binarySwapTwo

open Classical in
/-- Two involution classes and the coordinate three-cycle yield at least 561
spanning classes in source dimension four and target dimension three. -/
theorem five_hundred_sixty_one_le_spanning_classes_four_three_of_cycle_bound
    (hCycle : 330 ≤ Nat.card (InvariantQuadraticKernel 4 3 (binaryPermAut binaryCycleThreeFour))) :
    561 ≤ ((spanning 4 3).image (hclass 4 3)).card := by
  let : Finite SourceAut := finite_addAut 4
  let : Fintype SourceAut := Fintype.ofFinite _
  let A₀ : SourceAut := AddEquiv.refl _
  let weight (A : SourceAut) := Nat.card (InvariantQuadraticKernel 4 3 A)
  let select (P : SourceAut → Prop) := (univ : Finset SourceAut).filter P
  let S := select (conjugateTo binarySwapOne)
  let T := select (conjugateTo binarySwapTwo)
  let U := select (conjugateTo binaryCycleThreeFour)
  have weighted (P : SourceAut → Prop) {m b : ℕ} (hm : m ≤ Nat.card {A // P A})
      (hb : ∀ A, P A → b ≤ weight A) : m * b ≤ ∑ A ∈ select P, weight A := by
    let e : {A // P A} ≃ select P := Equiv.subtypeEquivRight fun A => by simp [select]
    have hc : m ≤ (select P).card := by
      rwa [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe] at hm
    calc
      _ ≤ (select P).card * b := Nat.mul_le_mul_right _ hc
      _ = ∑ _A ∈ select P, b := by simp
      _ ≤ _ := sum_le_sum fun A hA => hb A (by simpa [select] using hA)
  have hS : 105 * 25923 ≤ ∑ A ∈ S, weight A := by
    apply weighted
    · rw [card_conjugateTo]
      exact card_binarySwapOne_orbit_ge
    · exact swapOne_count
  have hT : 210 * 8835 ≤ ∑ A ∈ T, weight A := by
    apply weighted
    · rw [card_conjugateTo]
      exact card_binarySwapTwo_orbit_ge
    · exact swapTwo_count
  have hU : 1120 * 330 ≤ ∑ A ∈ U, weight A := by
    apply weighted
    · exact card_conjugateTo_binaryCycleThreeFour_ge
    · intro A h
      change 330 ≤ Nat.card (InvariantQuadraticKernel 4 3 A)
      rw [card_invariantQuadraticKernel_eq_of_isConj 3 h]
      exact hCycle
  have hST : Disjoint S T := by
    refine disjoint_left.mpr fun A hSA hTA => ?_
    have h₁ : conjugateTo binarySwapOne A := by simpa [S, select] using hSA
    have h₂ : conjugateTo binarySwapTwo A := by simpa [T, select] using hTA
    have hr₁ := (quadratic_displacement_rank_eq_of_isConj h₁).trans quadratic_rank_binarySwapOne
    have hr₂ := (quadratic_displacement_rank_eq_of_isConj h₂).trans quadratic_rank_binarySwapTwo
    omega
  have hSU : Disjoint (S ∪ T) U := by
    refine disjoint_left.mpr fun A hSTA hUA => ?_
    have hU' : conjugateTo binaryCycleThreeFour A := by simpa [U, select] using hUA
    rcases mem_union.mp hSTA with hSA | hTA
    · exact not_conjugateTo_swap_and_cycle swapOne_sq (by simpa [S, select] using hSA) hU'
    · exact not_conjugateTo_swap_and_cycle swapTwo_sq (by simpa [T, select] using hTA) hU'
  have hA₀ : A₀ ∉ (S ∪ T) ∪ U := by
    intro hA
    rcases mem_union.mp hA with hST' | hU'
    · rcases mem_union.mp hST' with hS' | hT'
      · have h : conjugateTo binarySwapOne A₀ := by simpa [S, select] using hS'
        have hr := quadratic_displacement_rank_eq_of_isConj h
        rw [displacement_rank_refl, quadratic_rank_binarySwapOne] at hr
        omega
      · have h : conjugateTo binarySwapTwo A₀ := by simpa [T, select] using hT'
        have hr := quadratic_displacement_rank_eq_of_isConj h
        rw [displacement_rank_refl, quadratic_rank_binarySwapTwo] at hr
        omega
    · have h : conjugateTo binaryCycleThreeFour A₀ := by simpa [U, select] using hU'
      exact conjugateTo_cycle_ne_one h rfl
  have hA₀count : 6347715 ≤ weight A₀ := identity_count
  have hsum : 11294580 ≤ quadraticInvariantKernelSum 4 3 := calc
    11294580 = 6347715 + 105 * 25923 + 210 * 8835 + 1120 * 330 := by decide +kernel
    _ ≤ weight A₀ + ((∑ A ∈ S, weight A) + ∑ A ∈ T, weight A) + ∑ A ∈ U, weight A := by
      omega
    _ = ∑ A ∈ insert A₀ ((S ∪ T) ∪ U), weight A := by
      rw [sum_insert hA₀, sum_union hSU, sum_union hST, Nat.add_assoc]
    _ ≤ ∑ A : SourceAut, weight A :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    _ = quadraticInvariantKernelSum 4 3 := rfl
  have hclasses := spanning_classes_mul_glCard_eq_invariantKernelSum 4 3
  rw [show glCard 4 = 20160 by decide +kernel] at hclasses
  omega

open Classical in
/-- There are at least 561 spanning classes in source dimension four and target dimension three. -/
theorem five_hundred_sixty_one_le_spanning_classes_four_three :
    561 ≤ ((spanning 4 3).image (hclass 4 3)).card :=
  five_hundred_sixty_one_le_spanning_classes_four_three_of_cycle_bound
    three_hundred_thirty_le_cycleThree_invariantQuadraticKernel

open Classical in
/-- There are at least 560 spanning classes in source dimension four and target dimension three. -/
theorem five_hundred_sixty_le_spanning_classes_four_three :
    560 ≤ ((spanning 4 3).image (hclass 4 3)).card :=
  (by decide : 560 ≤ 561).trans five_hundred_sixty_one_le_spanning_classes_four_three

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.five_hundred_sixty_one_le_spanning_classes_four_three_of_cycle_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.five_hundred_sixty_one_le_spanning_classes_four_three_of_cycle_bound

/-- info: 'Erdos1160.Higman.five_hundred_sixty_one_le_spanning_classes_four_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.five_hundred_sixty_one_le_spanning_classes_four_three
