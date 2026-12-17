module

public import Erdos1160.HigmanBadFamilies
public import Erdos1160.HigmanDisjointFamily
public import Erdos1160.HigmanSpanningCount

/-!
# The disjoint Higman lower bound

The exact spanning count loses at most the union bound for bad
directions. The remaining coefficients describe groups outside the
classes supplied by adjoining a direct factor of order two.
-/

@[expose] public section

open Finset

namespace Erdos1160.Higman

/-- The exact spanning count is at most the disjoint-family contribution
with its orbit factor plus the number of families allowed to be bad. -/
theorem disjoint_higman_count (d k : ℕ) (hpos : 0 < d + k) (hk : k ≤ d * (d + 1) / 2) :
    (∏ i : Fin k, (2 ^ (d * (d + 1) / 2) - 2 ^ i.val)) ≤
      glCard d * glCard k * (g (2 ^ (d + k)) - g (2 ^ (d + k - 1))) +
        (2 ^ d - 1) * 2 ^ (k * (d * (d + 1) / 2 - d)) := by
  classical
  let S := spanning d k
  let T := spanningWithoutBadQuadraticDirection d k
  let U := (univ : Finset (Idx d → Fin k → ZMod 2)).filter
    fun b => ∃ v : Fin d → ZMod 2, v ≠ 0 ∧ BadQuadraticDirection b v
  have hTS : T ⊆ S := filter_subset _ _
  have hbad : S \ T ⊆ U := by
    intro b hb
    obtain ⟨hbS, hbT⟩ := mem_sdiff.mp hb
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    by_contra h
    exact hbT (mem_filter.mpr ⟨hbS, by simpa only [BadQuadraticDirection] using h⟩)
  calc
    _ = #S := (card_spanning_eq_prod d k hk).symm
    _ = #T + #(S \ T) := by rw [add_comm, card_sdiff_add_card_eq_card hTS]
    _ ≤ _ := Nat.add_le_add (card_spanning_without_bad_le d k hpos)
      ((card_le_card hbad).trans (card_bad_quadratic_families_le d k))

/-- A certificate below the exact retained family count bounds the
difference of the two consecutive dyadic counts. -/
theorem lt_disjoint_higman_gap_of_certificate (d k B : ℕ) (hpos : 0 < d + k)
    (hk : k ≤ d * (d + 1) / 2)
    (h : glCard d * glCard k * B + (2 ^ d - 1) * 2 ^ (k * (d * (d + 1) / 2 - d)) <
      ∏ i : Fin k, (2 ^ (d * (d + 1) / 2) - 2 ^ i.val)) :
    B < g (2 ^ (d + k)) - g (2 ^ (d + k - 1)) := by
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right (h.trans_le (disjoint_higman_count d k hpos hk)))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.disjoint_higman_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.disjoint_higman_count
