module

public import Erdos1160.HigmanClassTwoTailContribution
public import Erdos1160.TwoGroupCentralSquares
public import Erdos1160.TwoGroupCentralSquaresThirdLayerTwo

import Mathlib.Tactic.Ring

@[expose] public section

open CategoryTheory Subgroup

namespace Erdos1160

private theorem hasCentralElementarySquares_of_central_firstLayer_card_one {G : Type*} [Group G]
    (h : exponentTwoLayer (⊤ : Subgroup G) ≤ center G)
    (hc : Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 1) :
    Higman.HasCentralElementarySquares G := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let T := closure (Set.range fun g : G => g ^ 2)
  have hT : T ≤ R := by
    change closure (Set.range fun g : G => g ^ 2) ≤ _
    rw [Subgroup.closure_le]
    rintro _ ⟨g, rfl⟩
    exact square_mem_exponentTwoLayer (mem_top g)
  have hc' : exponentTwoLayer R = ⊥ := Subgroup.card_eq_one.mp hc
  refine ⟨hT.trans h, fun x => ?_⟩
  have hs : (x : G) ^ 2 ∈ exponentTwoLayer R := square_mem_exponentTwoLayer (hT x.property)
  rw [hc', Subgroup.mem_bot] at hs
  exact Subtype.ext hs

/-- All groups with central first exponent-two layer fit three terms in the
effective 2-group upper bound. -/
theorem central_firstLayer_classes_le_tail (n : ℕ) (hn : 256 ≤ n) :
    (gWith (fun G => exponentTwoLayer (⊤ : Subgroup G) ≤ center G) (2 ^ n) : ℝ) ≤
      3 * (2 : ℝ) ^ (higmanExponent (n + 1) - n) := by
  let P (G : FiniteGrp.{0}) := exponentTwoLayer (⊤ : Subgroup G) ≤ center G
  let A (G : FiniteGrp.{0}) := Higman.HasCentralElementarySquares G
  let B := HasCentralSquaresOfThirdLayerOrder 1
  let C := HasCentralSquaresLargeThirdLayer
  have hcover : classesWith P (2 ^ n) ⊆
      (classesWith A (2 ^ n) ∪ classesWith B (2 ^ n)) ∪ classesWith C (2 ^ n) := by
    rintro _ ⟨G, ⟨hG, hp⟩, rfl⟩
    let T := exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))
    have hdvd : Nat.card T ∣ 2 ^ n := hG ▸ card_subgroup_dvd_card T
    obtain ⟨s, _, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    rcases s with _ | s
    · exact Or.inl (Or.inl ⟨G, ⟨hG, hasCentralElementarySquares_of_central_firstLayer_card_one hp hs⟩, rfl⟩)
    rcases s with _ | s
    · exact Or.inl (Or.inr ⟨G, ⟨hG, hp, hs⟩, rfl⟩)
    · exact Or.inr ⟨G, ⟨hG, s + 2, by omega, hp, hs⟩, rfl⟩
  have hfinite := ((classesWith_finite A (2 ^ n)).union (classesWith_finite B (2 ^ n))).union
    (classesWith_finite C (2 ^ n))
  have hcount : gWith P (2 ^ n) ≤ gWith A (2 ^ n) + gWith B (2 ^ n) + gWith C (2 ^ n) :=
    (Set.ncard_le_ncard hcover hfinite).trans <|
      (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
  let J := (2 : ℝ) ^ (higmanExponent (n + 1) - n)
  calc
    _ ≤ (gWith A (2 ^ n) : ℝ) + (gWith B (2 ^ n) : ℝ) + (gWith C (2 ^ n) : ℝ) := by
      exact_mod_cast hcount
    _ ≤ J + J + J := add_le_add
        (add_le_add (Higman.central_elementary_square_count_le_tail hn)
          (central_squares_thirdLayerTwo_classes_le n (by omega)))
        (central_squares_large_thirdLayer_classes_le n (by omega))
    _ = _ := by unfold J; ring

end Erdos1160

/-- info: 'Erdos1160.central_firstLayer_classes_le_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.central_firstLayer_classes_le_tail
