module

public import Erdos1160.OrderOneHundredTwentyEightRankFiveCount
import all Erdos1160.OrderOneHundredTwentyEightRankFive
import all Erdos1160.OrderOneHundredTwentyEightRankFiveCount
import all Erdos1160.HigmanClassTwoContribution
import Erdos1160.HigmanQuadraticKernelEstimate

/-!
# Shared spectral bounds for the rank-five groups of order 128

Automorphisms whose fixed spaces have dimension at most two share a
single cardinal cap in the Burnside numerator.
-/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160.Higman

private def rankFiveFixedSpaceBucket (f : ℕ) : Fin 3 :=
  if f ≤ 2 then 0 else if f = 3 then 1 else 2

private def rankFiveInvariantKernelCap : Fin 3 → ℕ := ![16384, 1048576, 16777216]

private theorem rankFive_spectral_arithmetic : ∀ f : Fin 5,
    2 ^ (2 * (5 * (max f.val ((5 - f.val) / 2) + 1) / 2)) ≤
      rankFiveInvariantKernelCap (rankFiveFixedSpaceBucket f.val) := by
  decide +kernel

/-- Group the equal spectral caps before charging the total number of automorphisms. -/
theorem quadraticInvariantKernelSum_rank_five_le : quadraticInvariantKernelSum 5 2 ≤ 234741197483 := by
  classical
  let V := Fin 5 → ZMod 2
  let G := AddAut V
  let identity : G := AddEquiv.refl V
  let G' := {A : G // A ≠ identity}
  let S (A : G) := Nat.card (InvariantQuadraticKernel 5 2 A)
  let f (A : G) := Module.finrank (ZMod 2) (A.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker
  let bucket (A : G') := rankFiveFixedSpaceBucket (f A.val)
  let : Finite G := finite_addAut 5
  let : Fintype G := Fintype.ofFinite G
  have hpoint (A : G') : S A.val ≤ rankFiveInvariantKernelCap (bucket A) :=
    (card_invariantQuadraticKernel_le_spectral_pow 5 2 A.val).trans
      (rankFive_spectral_arithmetic ⟨f A.val, finrank_fixed_lt_of_ne_identity 5 A.val A.property⟩)
  let counts : Fin 3 → ℕ := ![9999360, 59520, 496]
  have hcountZero : Nat.card {A : G' // bucket A = 0} ≤ 9999360 := by
    calc
      _ ≤ Nat.card G := Nat.card_le_card_of_injective (fun A => A.val.val)
        (fun _ _ h => Subtype.ext (Subtype.ext h))
      _ = 9999360 := (card_addAut_eq_glCard 5).trans (by decide +kernel)
  have hcountHigh (j : Fin 3) (q : ℕ) (hQ : ∀ A : G', bucket A = j → f A.val = q) :
      Nat.card {A : G' // bucket A = j} ≤ gaussCard 5 q * (2 ^ (q * (5 - q)) * glCard (5 - q)) := by
    let encode (A : {A : G' // bucket A = j}) : {A : G // f A = q} :=
      ⟨A.val.val, hQ A.val A.property⟩
    exact (Nat.card_le_card_of_injective encode (fun _ _ h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : {A : G // f A = q} => z.val) h)))).trans
      (card_fixedSubspace_finrank_eq_le 5 q)
  have hcardThree : Nat.card {A : G' // bucket A = 1} ≤ 59520 := by
    refine (hcountHigh 1 3 (fun A hA => ?_)).trans_eq ?_
    · have h : ∀ j : Fin 5, rankFiveFixedSpaceBucket j.val = 1 → j.val = 3 := by decide +kernel
      exact h ⟨f A.val, finrank_fixed_lt_of_ne_identity 5 A.val A.property⟩ hA
    · rw [← gaussProduct_eq_gaussCard]
      decide +kernel
  have hcardFour : Nat.card {A : G' // bucket A = 2} ≤ 496 := by
    refine (hcountHigh 2 4 (fun A hA => ?_)).trans_eq ?_
    · have h : ∀ j : Fin 5, rankFiveFixedSpaceBucket j.val = 2 → j.val = 4 := by decide +kernel
      exact h ⟨f A.val, finrank_fixed_lt_of_ne_identity 5 A.val A.property⟩ hA
    · rw [← gaussProduct_eq_gaussCard]
      decide +kernel
  have hcount (j : Fin 3) : Nat.card {A : G' // bucket A = j} ≤ counts j := by
    fin_cases j
    · exact hcountZero
    · exact hcardThree
    · exact hcardFour
  have hnonidentity : (∑ A : G', S A.val) ≤
      ∑ j : Fin 3, counts j * rankFiveInvariantKernelCap j := by
    calc
      _ ≤ ∑ A : G', rankFiveInvariantKernelCap (bucket A) := sum_le_sum fun A _ => hpoint A
      _ = ∑ j : Fin 3, Nat.card {A : G' // bucket A = j} * rankFiveInvariantKernelCap j := by
        rw [← Fintype.sum_fiberwise' bucket rankFiveInvariantKernelCap]
        apply sum_congr rfl
        intro j _
        rw [sum_const_nat (fun _ _ => rfl), card_univ, ← Nat.card_eq_fintype_card]
      _ ≤ _ := sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hcount j)
  have hidentity : S identity ≤ 178940587 := by
    refine (card_invariantQuadraticKernel_le_gauss 5 2 identity).trans_eq ?_
    rw [← gaussProduct_eq_gaussCard]
    decide +kernel
  change (∑ A : G, S A) ≤ 234741197483
  rw [Fintype.sum_eq_add_sum_subtype_ne S identity]
  exact (Nat.add_le_add hidentity hnonidentity).trans_eq (by decide +kernel)

end Erdos1160.Higman

namespace Erdos1160

open Higman

open Classical in
private theorem order128_rankFive_centralElementarySquares_le_23475 :
    gWith (fun G => Group.rank G = 5 ∧ Higman.HasCentralElementarySquares G) 128 ≤ 23475 := by
  let B := ((Higman.spanning 5 2).image (Higman.hclass 5 2))
  have hBcover :
      gWith (fun G => Group.rank G = 5 ∧ Higman.HasCentralElementarySquares G) 128 ≤ B.card :=
    classCount_le_finite_image _ Higman.Spans 128 (Higman.hclass 5 2) (Higman.spanning 5 2)
      (fun _ hb => by simpa only [Higman.spanning, Finset.mem_filter, Finset.mem_univ, true_and] using hb)
      order128_rankFive_higman_class
  have hProd : B.card * Higman.glCard 5 ≤ 234741197483 :=
    (Higman.spanning_classes_mul_glCard_eq_invariantKernelSum 5 2).le.trans
      Higman.quadraticInvariantKernelSum_rank_five_le
  have hnum : 234741197483 / Higman.glCard 5 ≤ 23475 := by decide +kernel
  have hB := (Nat.div_le_div_right hProd).trans hnum
  rw [Nat.mul_div_cancel _ (by decide : 0 < Higman.glCard 5)] at hB
  exact hBcover.trans hB

/-- The order-128 groups of rank five with central Frattini subgroup
contribute at most 23667 classes. -/
theorem order128_rankFive_central_frattini_le_23667 :
    gWith (fun G => Group.rank G = 5 ∧ frattini G ≤ center G) 128 ≤ 23667 := by
  let A (G : FiniteGrp.{0}) := Group.rank G = 5 ∧ Higman.HasCentralElementarySquares G
  let B (G : FiniteGrp.{0}) := Group.rank G = 5 ∧ HasCentralSquaresOfThirdLayerOrder 1 G
  have h := Higman.gWith_le_sum_of_order_cover (fun b : Bool => if b then A else B)
    (P := fun G => Group.rank G = 5 ∧ frattini G ≤ center G) (n := 128) (by
      rintro G hG ⟨hr, hc⟩
      let R := exponentTwoLayer (⊤ : Subgroup G)
      let K := exponentTwoLayer R
      have hp : IsPGroup 2 G := IsPGroup.of_card (n := 7) hG
      have hcent : R ≤ center G := (exponentTwoLayer_top_eq_frattini hp).le.trans hc
      have hKle : Nat.card K ≤ 2 := order128_rankFive_nextLayer_card_le hG hr
      have hpos : 0 < Nat.card K := Nat.card_pos
      by_cases h1 : Nat.card K = 1
      · refine ⟨true, hr, ?_⟩
        have hs : closure (Set.range fun g : G => g ^ 2) ≤ R :=
          (closure_le _).mpr (by rintro _ ⟨g, rfl⟩; exact square_mem_exponentTwoLayer (mem_top g))
        refine ⟨hs.trans hcent, fun x => ?_⟩
        have hx : (x : G) ^ 2 ∈ K := square_mem_exponentTwoLayer (hs x.property)
        rw [K.eq_bot_of_card_eq h1, mem_bot] at hx
        exact Subtype.ext hx
      · exact ⟨false, hr, hcent, by change Nat.card K = 2; omega⟩)
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false] at h
  have hB : gWith B 128 ≤ 192 := rank_centralSquares_thirdLayerTwo_classes_le 5 2
  exact h.trans (Nat.add_le_add order128_rankFive_centralElementarySquares_le_23475 hB)

/-- At most 26739 classes of groups of order 128 have generator rank five. -/
theorem g_one_hundred_twenty_eight_rank_five_le_26739 :
    gWith (fun G : FiniteGrp.{0} => Group.rank G = 5) 128 ≤ 26739 := by
  let A (G : FiniteGrp.{0}) := Group.rank G = 5 ∧ frattini G ≤ center G
  let B (G : FiniteGrp.{0}) := Group.rank G = 5 ∧ ¬ frattini G ≤ center G
  have h := gWith_le_sum_of_order_cover (fun b : Bool => if b then A else B)
    (P := fun G : FiniteGrp.{0} => Group.rank G = 5) (n := 128) (by
      intro G _ hr
      by_cases hc : frattini G ≤ center G
      · exact ⟨true, hr, hc⟩
      · exact ⟨false, hr, hc⟩)
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_false] at h
  exact h.trans (Nat.add_le_add order128_rankFive_central_frattini_le_23667
    order128_rankFive_noncentral_frattini_le)

end Erdos1160

/--
info: 'Erdos1160.g_one_hundred_twenty_eight_rank_five_le_26739' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_twenty_eight_rank_five_le_26739
