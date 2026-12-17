module

public import Erdos1160.HigmanQuadraticRank
import Mathlib.Tactic.NormNum.GCD

/-!
# A lower bound from selected quadratic coordinate changes

The identity contribution is bounded below by the count of spanning
coefficient families. Two disjoint collections of other coordinate changes
can then be added to the Burnside sum.
-/

@[expose] public section

namespace Erdos1160.Higman

open Finset

private theorem binaryLinearAut_card (k : ℕ) :
    Nat.card ((Fin k → ZMod 2) ≃ₗ[ZMod 2] (Fin k → ZMod 2)) = glCard k := by
  let V := Fin k → ZMod 2
  let e : (V ≃ₗ[ZMod 2] V) ≃ AddAut V :=
    { toFun := LinearEquiv.toAddEquiv
      invFun := fun f => { f with map_smul' := (f.toAddMonoidHom.toZModLinearMap 2).map_smul }
      left_inv := fun f => LinearEquiv.ext fun _ => rfl
      right_inv := fun f => AddEquiv.ext fun _ => rfl }
  exact (Nat.card_congr e).trans (card_addAut_eq_glCard k)

/-- Each kernel for the identity coordinate change has one spanning
coefficient family for each choice of quotient coordinates. -/
theorem card_identity_invariant_quadratic_kernel_mul (d k : ℕ) :
    Nat.card (InvariantQuadraticKernel d k (AddEquiv.refl _)) * glCard k = (spanning d k).card := by
  classical
  let A := AddEquiv.refl (Fin d → ZMod 2)
  let V := Idx d → ZMod 2
  let W := Fin k → ZMod 2
  let T := {f : V →ₗ[ZMod 2] W // Function.Surjective f ∧
    f.ker.map (quadraticCoordinateEquiv A).toLinearMap = f.ker}
  have hA : quadraticCoordinateEquiv A = 1 :=
    (quadraticCoordinateEquiv_eq_one_iff A).mpr rfl
  let e : SpanningFamily d k ≃ T :=
    (spanningFamilyEquivSurjectiveLinearMap d k).trans
      (Equiv.subtypeEquivRight fun f => by
        change Function.Surjective f ↔ Function.Surjective f ∧
          f.ker.map (quadraticCoordinateEquiv A).toLinearMap = f.ker
        rw [hA]
        constructor
        · intro hf
          exact ⟨hf, Submodule.map_id _⟩
        · exact And.left)
  let e' : SpanningFamily d k ≃ (spanning d k) :=
    Equiv.subtypeEquivRight fun b => by simp [spanning]
  calc
    _ = Nat.card T := by
      change Nat.card (InvariantQuadraticKernel d k A) * glCard k = Nat.card T
      rw [← binaryLinearAut_card, ← card_surjectionsWithInvariantKernel]
    _ = Nat.card (SpanningFamily d k) := (Nat.card_congr e).symm
    _ = (spanning d k).card := by
      rw [Nat.card_congr e', Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem identity_card_lower :
    6341389 ≤ Nat.card (InvariantQuadraticKernel 4 3 (AddEquiv.refl _)) := by
  classical
  have h := card_identity_invariant_quadratic_kernel_mul 4 3
  have hbad := card_not_spanning_le 4 3
  have htotal : #(univ : Finset (Idx 4 → Fin 3 → ZMod 2)) = 1073741824 := by
    rw [card_univ, Fintype.card_pi]
    norm_num [Finset.prod_const, card_idx]
  have hsplit := card_sdiff_add_card_eq_card (subset_univ (spanning 4 3))
  have hgl : glCard 3 = 168 := by decide +kernel
  norm_num [card_idx] at hbad
  rw [hgl] at h
  omega

/-- The identity and two disjoint sets of nonidentity coordinate changes
contribute their weighted kernel counts to the Burnside sum. -/
theorem quadraticInvariantKernelSum_lower_of_disjoint
    {d k a p q b c : ℕ} (P Q : AddAut (Fin d → ZMod 2) → Prop)
    (hP0 : ¬ P (AddEquiv.refl _)) (hQ0 : ¬ Q (AddEquiv.refl _))
    (hdisj : ∀ A, P A → Q A → False)
    (hP : p ≤ Nat.card {A // P A}) (hQ : q ≤ Nat.card {A // Q A})
    (hId : a ≤ Nat.card (InvariantQuadraticKernel d k (AddEquiv.refl _)))
    (hPcount : ∀ A, P A → b ≤ Nat.card (InvariantQuadraticKernel d k A))
    (hQcount : ∀ A, Q A → c ≤ Nat.card (InvariantQuadraticKernel d k A)) :
    a + p * b + q * c ≤ quadraticInvariantKernelSum d k := by
  classical
  let X := AddAut (Fin d → ZMod 2)
  let : Finite X := finite_addAut d
  let : Fintype X := Fintype.ofFinite X
  let A₀ : X := AddEquiv.refl _
  let f (A : X) := Nat.card (InvariantQuadraticKernel d k A)
  let s := (univ : Finset X).filter P
  let t := (univ : Finset X).filter Q
  have hs : p ≤ s.card := by
    let e : {A // P A} ≃ s := Equiv.subtypeEquivRight fun A => by simp [s]
    rwa [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe] at hP
  have ht : q ≤ t.card := by
    let e : {A // Q A} ≃ t := Equiv.subtypeEquivRight fun A => by simp [t]
    rwa [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe] at hQ
  have hst : Disjoint s t := by
    refine disjoint_left.mpr fun A hA hA' => ?_
    exact hdisj A (by simpa [s] using hA) (by simpa [t] using hA')
  have hA₀ : A₀ ∉ s ∪ t := by simpa [A₀, s, t] using And.intro hP0 hQ0
  have hsumS : p * b ≤ ∑ A ∈ s, f A := calc
    _ ≤ s.card * b := Nat.mul_le_mul_right _ hs
    _ = ∑ _A ∈ s, b := by simp
    _ ≤ _ := sum_le_sum fun A hA => hPcount A (by simpa [s] using hA)
  have hsumT : q * c ≤ ∑ A ∈ t, f A := calc
    _ ≤ t.card * c := Nat.mul_le_mul_right _ ht
    _ = ∑ _A ∈ t, c := by simp
    _ ≤ _ := sum_le_sum fun A hA => hQcount A (by simpa [t] using hA)
  calc
    a + p * b + q * c ≤ f A₀ + (∑ A ∈ s, f A) + ∑ A ∈ t, f A :=
      Nat.add_le_add (Nat.add_le_add hId hsumS) hsumT
    _ = ∑ A ∈ insert A₀ (s ∪ t), f A := by rw [sum_insert hA₀, sum_union hst, Nat.add_assoc]
    _ ≤ ∑ A : X, f A :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.zero_le _
    _ = quadraticInvariantKernelSum d k := rfl

/-- Lower bounds for two disjoint sets of nonidentity coordinate changes
suffice for the indicated order-128 count. -/
theorem five_hundred_forty_two_le_g_one_twenty_eight_of_invariant_counts
    (P Q : AddAut (Fin 4 → ZMod 2) → Prop)
    (hP0 : ¬ P (AddEquiv.refl _)) (hQ0 : ¬ Q (AddEquiv.refl _))
    (hdisj : ∀ A, P A → Q A → False)
    (hP : 105 ≤ Nat.card {A // P A}) (hQ : 210 ≤ Nat.card {A // Q A})
    (hPcount : ∀ A, P A → 25923 ≤ Nat.card (InvariantQuadraticKernel 4 3 A))
    (hQcount : ∀ A, Q A → 8835 ≤ Nat.card (InvariantQuadraticKernel 4 3 A)) :
    542 ≤ g 128 := by
  classical
  have hsum : 10918654 ≤ quadraticInvariantKernelSum 4 3 :=
    (show 10918654 = 6341389 + 105 * 25923 + 210 * 8835 by decide +kernel).le.trans
      (quadraticInvariantKernelSum_lower_of_disjoint P Q hP0 hQ0 hdisj hP hQ
        identity_card_lower hPcount hQcount)
  have hclasses := spanning_classes_mul_glCard_eq_invariantKernelSum 4 3
  have hgl : glCard 4 = 20160 := by decide +kernel
  have hcard : (((spanning 4 3).image (hclass 4 3)).card) ≤ g 128 := by
    rw [g, ← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard ?_ (classes_finite _)
    intro x hx
    obtain ⟨b, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
    exact ⟨FiniteGrp.of (HG b), card_HG b, rfl⟩
  rw [hgl] at hclasses
  omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.five_hundred_forty_two_le_g_one_twenty_eight_of_invariant_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.five_hundred_forty_two_le_g_one_twenty_eight_of_invariant_counts
