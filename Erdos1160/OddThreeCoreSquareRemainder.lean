module

public import Erdos1160.MixedQuadraticDihedralPointwise
public import Erdos1160.NormalTwoCentralSquarePointwise
public import Erdos1160.NormalThreeReplacementCount

/-! # The odd-part-three remainder after counting central elementary squares -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Higman

/-- Some Sylow two-subgroup has a normal core whose squares generate
a central elementary abelian subgroup. -/
def HasCentralElementaryCoreSquares (G : FiniteGrp.{0}) : Prop :=
  ∃ P : Sylow 2 G, HasCentralElementarySquares (P : Subgroup G).normalCore

/-- A cover of the groups of the specified order gives an upper bound on their class count. -/
theorem gWith_le_add_of_order_cover {n : ℕ} {P Q R : FiniteGrp.{0} → Prop}
    (h : ∀ G : FiniteGrp.{0}, Nat.card G = n → P G → Q G ∨ R G) :
    gWith P n ≤ gWith Q n + gWith R n := by
  have hsub : classesWith P n ⊆ classesWith Q n ∪ classesWith R n := by
    rintro _ ⟨G, ⟨hG, hp⟩, rfl⟩
    rcases h G hG hp with hq | hr
    · exact Or.inl ⟨G, ⟨hG, hq⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, hr⟩, rfl⟩
  exact (Set.ncard_le_ncard hsub ((classesWith_finite _ _).union
    (classesWith_finite _ _))).trans (Set.ncard_union_le _ _)

/-- At odd part three, the normal and nonnormal Sylow two cases together
use at most a sixty-fourth of the reserved dyadic count when the Sylow
three-subgroup is nonnormal and the binary core has central elementary squares. -/
theorem odd_three_central_elementary_core_squares_le {n : ℕ} (hn : 13 ≤ n) :
    64 * gWith (fun G => ¬ HasNormalThree G ∧ HasCentralElementaryCoreSquares G)
      (3 * 2 ^ (n + 1)) ≤
      gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (n + 3)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let A (G : FiniteGrp.{0}) := HasNormalSylowTwoKernel (fun P => HasCentralElementarySquares P) G ∧
    ¬ HasNormalThree G
  let D (G : FiniteGrp.{0}) := ∃ d, HasMixedOddThreeCentralSquareCore n d G
  have hcover := gWith_le_add_of_order_cover (n := 3 * 2 ^ (n + 1))
    (P := fun G => ¬ HasNormalThree G ∧ HasCentralElementaryCoreSquares G) (Q := A) (R := D) (by
      rintro G hG ⟨hthree, P, hsq⟩
      by_cases hnormal : (P : Subgroup G).Normal
      · have := hnormal
        rw [Subgroup.normalCore_eq_self] at hsq
        exact Or.inl ⟨⟨P, hnormal, hsq⟩, hthree⟩
      · have ht : ¬ HasNormalSylowTwo G := by
          rintro ⟨Q, hQ⟩
          let := Sylow.unique_of_normal Q hQ
          exact hnormal (Sylow.normal_of_subsingleton P)
        obtain ⟨_, hsize, _⟩ := odd_part_three_quotient_of_nonnormal_sylow_two P hG hnormal
        exact Or.inr ⟨_, ht, hthree, P, by simpa only [Nat.add_sub_cancel] using hsize, rfl, hsq⟩)
  have hA := normal_two_central_square_pointwise (a := n + 1) (by omega)
  have hD := mixed_quadratic_dihedral_pointwise hn
  rw [show 6 * 2 ^ n = 3 * 2 ^ (n + 1) by rw [pow_succ]; ring] at hD
  rw [show n + 1 + 2 = n + 3 by omega] at hA
  change 128 * gWith A _ ≤ _ at hA
  change 128 * gWith D _ ≤ _ at hD
  omega

/-- It suffices to pay for the exceptional cyclic-four replacements and
the nonnormal-three groups whose Sylow two core has more general squares. -/
theorem g_three_mul_two_pow_le_of_core_square_remainder {k : ℕ} (hk : 12 ≤ k)
    (hrem : 64 * (2 ^ (2 * (k + 1) + 1) * g (2 ^ (k + 1)) +
      2 ^ (2 * k + 1) * g (2 ^ k) + gWith (fun G => ¬ HasNormalThree G ∧
        ¬ HasCentralElementaryCoreSquares G) (3 * 2 ^ (k + 2))) ≤
      63 * gWith (fun G => ¬ HasNormalCyclicFourOutsideFrattini G) (2 ^ (k + 4))) :
    g (3 * 2 ^ (k + 2)) ≤ g (2 ^ (k + 4)) := by
  apply g_three_mul_two_pow_le_of_refined_cyclic_four_replacement_budget
  have hcovered := odd_three_central_elementary_core_squares_le (n := k + 1) (by omega)
  rw [show k + 1 + 1 = k + 2 by omega, show k + 1 + 3 = k + 4 by omega] at hcovered
  have hsplit := gWith_le_add_of_order_cover (n := 3 * 2 ^ (k + 2))
    (P := fun G => ¬ HasNormalThree G)
    (Q := fun G => ¬ HasNormalThree G ∧ HasCentralElementaryCoreSquares G)
    (R := fun G => ¬ HasNormalThree G ∧ ¬ HasCentralElementaryCoreSquares G)
    (fun G _ h => (em (HasCentralElementaryCoreSquares G)).imp (And.intro h) (And.intro h))
  omega

end Erdos1160

/-- info: 'Erdos1160.g_three_mul_two_pow_le_of_core_square_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_three_mul_two_pow_le_of_core_square_remainder
