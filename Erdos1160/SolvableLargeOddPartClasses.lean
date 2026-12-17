module

public import Erdos1160.EventualCoreOddHallRemainder

/-!
# The combined solvable allowance at large odd parts
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- A normal solvable odd Hall subgroup of the binary-core quotient forces
solvability of the original group. -/
theorem isSolvable_of_normal_solvable_hall_in_binary_core {G : FiniteGrp.{0}}
    (h : HasNormalSolvableHallInBinaryCoreQuotient (oddPart (Nat.card G)) G) :
    Group.IsSolvable G := by
  obtain ⟨P, hHall⟩ := h
  have hq := odd_oddPart (Nat.card_pos (α := G)).ne'
  obtain ⟨u, _, hQ, _⟩ := exists_card_sylow_core_quotient P
    (two_pow_mul_oddPart (Nat.card G)).symm hq.not_two_dvd_nat
  apply (isSolvable_iff_sylow_core_quotient P).2
  let Q := FiniteGrp.of (G ⧸ P.normalCore)
  change Group.IsSolvable Q
  change HasNormalSolvable (oddPart (Nat.card G)) Q at hHall
  obtain ⟨H, hNor, hSolv, hH⟩ := hHall
  let : H.Normal := hNor
  let : Group.IsSolvable H := hSolv
  have hQ' : Nat.card Q = 2 ^ u * oddPart (Nat.card G) := hQ
  have hquot : Nat.card (Q ⧸ H) = 2 ^ u := by
    have hmul := H.card_mul_index
    rw [H.index_eq_card, hH, hQ', mul_comm (2 ^ u)] at hmul
    exact Nat.eq_of_mul_eq_mul_left (Nat.ordCompl_pos 2 (Nat.card_pos (α := G)).ne') hmul
  let : Group.IsNilpotent (Q ⧸ H) := (IsPGroup.of_card (p := 2) hquot).isNilpotent
  exact Group.isSolvable_of_subgroup_quotient H

/-- The earlier counted classes and the solvable classes when the odd part
is at least thirty-three. -/
def HasNormalSylowTwoComplementOrSolvable (q : ℕ) (G : FiniteGrp.{0}) : Prop :=
  HasNormalSylowTwoWithSolvableComplementOrCoreOddHall q G ∨ (33 ≤ q ∧ Group.IsSolvable G)

/-- The solvable contribution at odd parts at least thirty-three replaces
the contribution from the corresponding core-quotient Hall classes. -/
theorem mul_sum_large_solvable_complement_or_solvable_classes_le
    {M C m : ℕ} (hpower : PowerUpperBound M C) (hm : 256 ≤ m) (hM : 56 * M ≤ 55 * m)
    (hbudget : 64 * C ≤ 2 ^ m)
    (hsolvable : 64 * (∑ n ∈ Ico 1 (2 ^ m) with 33 ≤ oddPart n,
      gWith (fun G => Group.IsSolvable G) n) ≤ g (2 ^ m)) :
    32 * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n,
      gWith (HasNormalSylowTwoComplementOrSolvable (oddPart n)) n) ≤ g (2 ^ m) := by
  classical
  let S := (Ico 1 (2 ^ m)).filter fun n => 17 ≤ oddPart n
  let T := (Ico 1 (2 ^ m)).filter fun n => 33 ≤ oddPart n
  let A (n : ℕ) := gWith (HasNormalSylowTwoWithSolvableComplement (oddPart n)) n
  let B (n : ℕ) := gWith (fun G => Group.IsSolvable G) n
  let U (n : ℕ) := gWith (HasNormalSylowTwoComplementOrSolvable (oddPart n)) n
  have hcount (n : ℕ) : U n ≤ A n + (if 33 ≤ oddPart n then B n else 0) := by
    by_cases hn : 33 ≤ oddPart n
    · rw [ite_eq_left hn]
      have hsub : classesWith (HasNormalSylowTwoComplementOrSolvable (oddPart n)) n ⊆
          classesWith (HasNormalSylowTwoWithSolvableComplement (oddPart n)) n ∪
            classesWith (fun G => Group.IsSolvable G) n := by
        rintro _ ⟨G, ⟨hG, h⟩, rfl⟩
        change (HasNormalSylowTwoWithSolvableComplement (oddPart n) G ∨
            (33 ≤ oddPart n ∧ HasNormalSolvableHallInBinaryCoreQuotient (oddPart n) G)) ∨
              (33 ≤ oddPart n ∧ Group.IsSolvable G) at h
        rcases h with (h | h) | h
        · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
        · have hHall : HasNormalSolvableHallInBinaryCoreQuotient (oddPart (Nat.card G)) G := by
            rw [hG]
            exact h.2
          exact Or.inr ⟨G, ⟨hG, isSolvable_of_normal_solvable_hall_in_binary_core hHall⟩, rfl⟩
        · exact Or.inr ⟨G, ⟨hG, h.2⟩, rfl⟩
      exact (Set.ncard_le_ncard hsub ((classesWith_finite _ n).union
        (classesWith_finite _ n))).trans (Set.ncard_union_le _ _)
    · rw [ite_eq_right hn, Nat.add_zero]
      apply Set.ncard_le_ncard _ (classesWith_finite _ n)
      apply Set.image_mono
      rintro G ⟨hG, h⟩
      change (HasNormalSylowTwoWithSolvableComplement (oddPart n) G ∨
          (33 ≤ oddPart n ∧ HasNormalSolvableHallInBinaryCoreQuotient (oddPart n) G)) ∨
            (33 ≤ oddPart n ∧ Group.IsSolvable G) at h
      rcases h with (h | h) | h
      · exact ⟨hG, h⟩
      · exact (hn h.1).elim
      · exact (hn h.1).elim
  have hfilter : S.filter (fun n => 33 ≤ oddPart n) = T := by
    ext n
    simp only [S, T, mem_filter]
    constructor
    · rintro ⟨⟨hn, _⟩, hq⟩
      exact ⟨hn, hq⟩
    · rintro ⟨hn, hq⟩
      exact ⟨⟨hn, by omega⟩, hq⟩
  have hsum : (∑ n ∈ S, U n) ≤ (∑ n ∈ S, A n) + (∑ n ∈ T, B n) := by
    calc
      _ ≤ ∑ n ∈ S, (A n + (if 33 ≤ oddPart n then B n else 0)) :=
        sum_le_sum fun n _ => hcount n
      _ = _ := by rw [sum_add_distrib, ← sum_filter, hfilter]
  have hA : 64 * (∑ n ∈ S, A n) ≤ g (2 ^ m) :=
    mul_sum_large_normal_sylow_two_solvable_complement_classes_le (L := 64)
      hpower hm hM hbudget
  have hB : 64 * (∑ n ∈ T, B n) ≤ g (2 ^ m) := hsolvable
  have hcombined := Nat.mul_le_mul_left 32 hsum
  rw [Nat.mul_add] at hcombined
  change 32 * (∑ n ∈ S, U n) ≤ g (2 ^ m)
  omega

end Erdos1160

/-- info: 'Erdos1160.mul_sum_large_solvable_complement_or_solvable_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_large_solvable_complement_or_solvable_classes_le
