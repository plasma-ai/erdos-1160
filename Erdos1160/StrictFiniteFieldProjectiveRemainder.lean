module

public import Erdos1160.FiniteFieldProjectiveCatalogue
public import Erdos1160.StrictLargeOddPartAfterSmallPermutationAndTwentyOneAndBinaryHeavy
import all Erdos1160.StrictLargeOddPartAfterSmallPermutation
import all Erdos1160.StrictLargeOddPartAfterSmallPermutationAndTwentyOneAndBinaryHeavy

/-!
# The strict odd-part complement after the projective matrix count
-/

public section

open Finset

namespace Erdos1160

open Classical in
noncomputable def strictFieldProjectiveOrders (m : ℕ) : Finset ℕ :=
  ((strictSmallPermutationOrders
      (fun n => oddPart n = 21 ∨ oddPart n = 27 ∨ PrimeFourthOddPartOrder n) m).filter
      (fun n => ¬strictHighOddBinaryHeavy m n)).filter (fun n => oddPart n ≠ 33)

/-- The original class predicate in the strict five-in-sixty-four remainder. -/
def strictBeforeFieldProjectiveClass (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  strictSmallPermutationRemainderClass m n G

def strictFieldProjectiveRemainderClass (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  strictSmallPermutationRemainderClass m n G ∧ ¬(7*n.factorization 2 ≤ 5*m ∧
    HasSolvableRadicalQuotientIn HasSmallResidueOrFieldProjectiveRepresentation G)

/-- The matrix family uses one of the twenty shares in the strict order-33 complement. -/
def StrictLargeOddPartAfterResidueAndFieldProjectiveAt (m : ℕ) : Prop :=
  256 * (∑ n ∈ strictFieldProjectiveOrders m, gWith (strictFieldProjectiveRemainderClass m n) n) ≤ 19*g (2^m)

theorem strictLargeOddPartAfterThirtyThree_of_residue_and_field_projective {m : ℕ} (hm : 256 ≤ m)
    (hother : StrictLargeOddPartAfterResidueAndFieldProjectiveAt m) : StrictLargeOddPartAfterThirtyThreeAndBinaryHeavyAt m := by
  classical
  let s := strictFieldProjectiveOrders m
  let L := HasSolvableRadicalQuotientIn HasSmallResidueOrFieldProjectiveRepresentation
  let R := strictFieldProjectiveRemainderClass m
  let flag (n : ℕ) := 7*n.factorization 2 ≤ 5*m
  have hrow (n : ℕ) : gWith (strictSmallPermutationRemainderClass m n) n ≤
      gWith (R n) n + (if flag n then gWith L n else 0) := by
    by_cases ha : flag n
    · let X : Fin 2 → FiniteGrp.{0} → Prop := ![R n, L]
      have hh := Higman.gWith_le_sum_of_order_cover X (n := n)
        (P := strictSmallPermutationRemainderClass m n) (by
          intro G _ hG
          by_cases hL : L G
          · exact ⟨1, hL⟩
          · exact ⟨0, hG, fun h => hL h.2⟩)
      simpa [X, Fin.sum_univ_two, ha] using hh
    · simpa [ha] using Higman.gWith_le_of_order_cover (n := n)
        (P := strictSmallPermutationRemainderClass m n) (Q := R n) (fun _ _ hG => ⟨hG, fun h => ha h.1⟩)
  have hallsum := sum_le_sum (s := s) fun n _ => hrow n
  rw [sum_add_distrib] at hallsum
  have hsub : s.filter flag ⊆ ((Ico 1 (2^m)).filter (fun n => 17 ≤ oddPart n ∧ flag n)) := by
    intro n hn
    obtain ⟨hs, hflag⟩ := mem_filter.mp hn
    simp only [s, strictFieldProjectiveOrders, strictSmallPermutationOrders, mem_filter] at hs
    exact mem_filter.mpr ⟨hs.1.1.1, hs.1.1.2.1, hflag⟩
  have hl := sum_le_sum_of_subset hsub (f := gWith L)
  rw [sum_filter] at hl
  have hlight := (Nat.mul_le_mul_left 256 hl).trans (mul_sum_binary_light_small_residue_or_field_projective_le hm)
  change 256 * (∑ n ∈ s, if flag n then gWith L n else 0) ≤ g (2^m) at hlight
  change 256 * (∑ n ∈ s, gWith (R n) n) ≤ 19*g (2^m) at hother
  change 64 * (∑ n ∈ s, gWith (strictSmallPermutationRemainderClass m n) n) ≤ 5*g (2^m)
  omega

end Erdos1160
