module

public import Erdos1160.HigmanGaussianExact
public import Erdos1160.HigmanQuadraticConjugacy
public import Erdos1160.HigmanSpanningCount
public import Erdos1160.HigmanSquareZeroLower
public import Erdos1160.OrderOneTwentyEightBurnsideLower
public import Erdos1160.QuadraticSwapRank
import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160.Higman

private abbrev V := Fin 3 → ZMod 2
private abbrev G := Multiplicative (AddAut V)
private abbrev std (i : Fin 3) : V := Pi.single i 1
private def swap : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private abbrev s : AddAut V := binaryPermAut swap
private abbrev Stab := MulAction.stabilizer (ConjAct G) (Multiplicative.ofAdd s)
private abbrev underlying (f : ConjAct G) : AddAut V :=
  Multiplicative.toAdd (ConjAct.ofConjAct f)
private abbrev Orbit := MulAction.orbit (ConjAct G) (Multiplicative.ofAdd s)

private theorem commutes (f : Stab) (x : V) :
    underlying f.val (s x) = s (underlying f.val x) := by
  have h := MulAction.mem_stabilizer_iff.mp f.property
  rw [ConjAct.smul_def, mul_inv_eq_iff_eq_mul] at h
  exact congrArg (fun F : G => Multiplicative.toAdd F x) h

private theorem s_std_zero : s (std 0) = std 1 := by decide +kernel
private theorem s_std_two : s (std 2) = std 2 := by decide +kernel

private def stabilizerCodeGood (w : V × V) : Bool :=
  let (a, b) := w
  decide (s a ≠ a ∧ s b = b ∧ b ≠ 0 ∧ b ≠ a + s a)

private theorem code_good (f : Stab) :
    stabilizerCodeGood (underlying f.val (std 0), underlying f.val (std 2)) = true := by
  let A := underlying f.val
  have h0 : s (A (std 0)) = A (std 1) := by
    simpa only [A, s_std_zero] using (commutes f (std 0)).symm
  have h2 : s (A (std 2)) = A (std 2) := by
    simpa only [A, s_std_two] using (commutes f (std 2)).symm
  apply decide_eq_true
  change s (A (std 0)) ≠ A (std 0) ∧ s (A (std 2)) = A (std 2) ∧
    A (std 2) ≠ 0 ∧ A (std 2) ≠ A (std 0) + s (A (std 0))
  refine ⟨?_, h2, ?_, ?_⟩
  · rw [h0]
    exact A.injective.ne (by decide +kernel)
  · intro h
    exact (by decide +kernel : std 2 ≠ 0) (A.injective (h.trans A.map_zero.symm))
  · rw [h0, ← A.map_add]
    exact A.injective.ne (by decide +kernel)

private theorem card_stab_le : Nat.card Stab ≤ 8 := by
  let encode (f : Stab) : {w : V × V // stabilizerCodeGood w = true} :=
    ⟨(underlying f.val (std 0), underlying f.val (std 2)), code_good f⟩
  have he : Function.Injective encode := by
    intro f g h
    have h0 := congrArg (fun w => w.val.1) h
    have h2 := congrArg (fun w => w.val.2) h
    change underlying f.val (std 0) = underlying g.val (std 0) at h0
    change underlying f.val (std 2) = underlying g.val (std 2) at h2
    have h1 : underlying f.val (std 1) = underlying g.val (std 1) := by
      rw [← s_std_zero, commutes f, commutes g, h0]
    apply Subtype.ext
    apply ConjAct.ofConjAct.injective
    apply Multiplicative.toAdd.injective
    let F := (underlying f.val).toAddMonoidHom.toZModLinearMap 2
    let G := (underlying g.val).toAddMonoidHom.toZModLinearMap 2
    have hlin : F = G := by
      apply (Pi.basisFun (ZMod 2) (Fin 3)).ext
      intro i
      rw [Pi.basisFun_apply]
      change underlying f.val (std i) = underlying g.val (std i)
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    exact AddEquiv.ext fun x => DFunLike.congr_fun hlin x
  have hcard : Fintype.card {w : V × V // stabilizerCodeGood w = true} = 8 := by
    decide +kernel
  exact (Nat.card_le_card_of_injective encode he).trans_eq
    (Nat.card_eq_fintype_card.trans hcard)

private def conjugateToSwap (A : AddAut V) : Prop :=
  IsConj (Multiplicative.ofAdd A) (Multiplicative.ofAdd s)

private theorem card_conjugates_ge : 21 ≤ Nat.card {A // conjugateToSwap A} := by
  have hsize : Nat.card Orbit * Nat.card Stab = 168 := by
    rw [← Nat.card_prod, Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup
      (ConjAct G) (Multiplicative.ofAdd s))]
    rw [Nat.card_congr (ConjAct.ofConjAct (G := G)).toEquiv,
      Nat.card_congr Multiplicative.toAdd, card_addAut_eq_glCard]
    decide +kernel
  have h := Nat.mul_le_mul_left (Nat.card Orbit) card_stab_le
  rw [hsize] at h
  let e : AddAut V ≃ G :=
    ⟨Multiplicative.ofAdd, Multiplicative.toAdd, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr (e.subtypeEquiv fun A => (ConjAct.mem_orbit_conjAct).symm)]
  change 21 ≤ Nat.card Orbit
  omega

private theorem displacement_rank_swap :
    Module.finrank (ZMod 2) ((quadraticCoordinateEquiv s).toLinearMap - LinearMap.id).range = 2 := by
  rw [quadratic_rank_binaryPermAut_of_involutive swap (by
    unfold Function.Involutive
    decide +kernel)]
  decide +kernel

private theorem not_conjugate_identity : ¬ conjugateToSwap (AddEquiv.refl _) := by
  intro h
  have hr := quadratic_displacement_rank_eq_of_isConj h
  rw [displacement_rank_swap, (quadraticCoordinateEquiv_eq_one_iff _).mpr rfl] at hr
  change Module.finrank (ZMod 2)
    ((LinearMap.id : (Idx 3 → ZMod 2) →ₗ[ZMod 2] (Idx 3 → ZMod 2)) -
      LinearMap.id).range = 2 at hr
  rw [sub_self, LinearMap.range_zero, finrank_bot] at hr
  omega

private theorem rank_two_involution_kernel_lower (A : AddAut V) (hA : conjugateToSwap A) :
    59 ≤ Nat.card (InvariantQuadraticKernel 3 4 A) := by
  let W := Idx 3 → ZMod 2
  let P := quadraticCoordinateEquiv A
  let T := P.toLinearMap - LinearMap.id
  have hs : Multiplicative.ofAdd s ^ 2 = 1 := by
    rw [pow_two]
    change s + s = 0
    apply AddEquiv.ext
    intro x
    funext i
    change x (swap (swap i)) = x i
    have h : Function.Involutive swap := by
      unfold Function.Involutive
      decide +kernel
    rw [h i]
  have hA2 := (show IsConj _ _ from hA).pow 2
  rw [hs] at hA2
  have hz : T.range ≤ T.ker := LinearMap.range_le_ker_iff.mpr
    (quadratic_displacement_comp_self_eq_zero (isConj_one_right.mp hA2.symm))
  have hr : Module.finrank (ZMod 2) T.range = 2 :=
    (quadratic_displacement_rank_eq_of_isConj hA).trans displacement_rank_swap
  have hW : Module.finrank (ZMod 2) W = 6 := by
    rw [Module.finrank_fintype_fun_eq_card, card_idx]
  let e (S : InvariantSubspace T 2) : InvariantQuadraticKernel 3 4 A := by
    refine ⟨S.val, ?_, ?_⟩
    · have h : S.val.map P.toLinearMap ≤ S.val := by
        rintro _ ⟨x, hx, rfl⟩
        have ht : P x - x ∈ S.val := S.property.2 ⟨x, hx, rfl⟩
        exact (sub_add_cancel (P x) x) ▸ Submodule.add_mem _ ht hx
      exact Submodule.eq_of_le_of_finrank_le h (P.finrank_map_eq S.val).ge
    · apply Nonempty.intro
      apply LinearEquiv.ofFinrankEq
      have h := S.val.finrank_quotient_add_finrank
      rw [S.property.1, hW] at h
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      omega
  let : Finite (Submodule (ZMod 2) W) := Finite.of_injective
    (fun U : Submodule (ZMod 2) W => (U : Set W)) SetLike.coe_injective
  have he : Function.Injective e := by
    intro S S' h
    exact Subtype.ext (congrArg (fun N : InvariantQuadraticKernel 3 4 A => N.val) h)
  have h := card_squareZero_invariant_succ_lower T hz 1
  dsimp only at h
  rw [hr, hW] at h
  norm_num at h
  rw [gaussCard_two_eq (by decide : 2 ≤ 4), gaussCard_one_eq (by decide : 1 ≤ 2),
    gaussCard_one_eq (by decide : 1 ≤ 4), gaussCard_one_eq (by decide : 1 ≤ 3)] at h
  norm_num at h
  exact h.trans (Nat.card_le_card_of_injective e he)

private theorem identity_card :
    651 ≤ Nat.card (InvariantQuadraticKernel 3 4 (AddEquiv.refl _)) := by
  have h := card_identity_invariant_quadratic_kernel_mul 3 4
  have hspan : #(spanning 3 4) = 13124160 := by
    rw [card_spanning_eq_prod 3 4 (by decide)]
    decide +kernel
  rw [show glCard 4 = 20160 by decide +kernel, hspan] at h
  omega

open Classical in
/-- The three-generator family with a four-dimensional square subgroup
contains at least twelve classes of order 128. -/
theorem twelve_le_spanning_classes_three_four :
    12 ≤ ((spanning 3 4).image (hclass 3 4)).card := by
  have hsum : 1890 ≤ quadraticInvariantKernelSum 3 4 := by
    change 651 + 21 * 59 + 0 * 0 ≤ _
    exact quadraticInvariantKernelSum_lower_of_disjoint conjugateToSwap (fun _ => False)
      not_conjugate_identity id (fun _ _ h => h) card_conjugates_ge (Nat.zero_le _)
      identity_card rank_two_involution_kernel_lower (fun _ h => h.elim)
  have hclasses := spanning_classes_mul_glCard_eq_invariantKernelSum 3 4
  rw [show glCard 3 = 168 by decide +kernel] at hclasses
  omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.twelve_le_spanning_classes_three_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.twelve_le_spanning_classes_three_four
