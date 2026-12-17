module

public import Erdos1160.FifteenTail
public import Erdos1160.HigmanSimsFinite8192Endpoint
public import Erdos1160.OddParts
public import Erdos1160.SmallPrimeTail
public import Erdos1160.SolvableNineFifteenTail

/-!
# Pointwise comparisons for small odd parts
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- At odd part `5`, `7`, `11`, or `13`, each order satisfies the individual
comparison with an eightfold saving once `m ≥ 25023`. -/
theorem eight_mul_g_le_g_two_pow_of_small_prime_oddPart {n m : ℕ}
    (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : 25023 ≤ m)
    (hodd : oddPart n ∈ ({5, 7, 11, 13} : Finset ℕ)) :
    8 * g n ≤ g (2 ^ m) := by
  have hlt : n < 2 ^ m := hnm.lt_of_ne (fun h => by
    rw [h, oddPart_two_pow] at hodd
    simp at hodd)
  have hmem : n ∈ (Ico 1 (2 ^ m)).filter
      (fun k => oddPart k ∈ ({5, 7, 11, 13} : Finset ℕ)) :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨hn, hlt⟩, hodd⟩
  have hsingle := single_le_sum (f := g) (fun _ _ => Nat.zero_le _) hmem
  have hbound : SmallPrimeOddPartBound 25023 := by
    have hcut : smallPrimeTailCutoff 25018 9 = 25023 := by decide
    rw [← hcut]
    exact smallPrimeOddPartBound_of_powerUpperBound powerUpperBound_finite_6144_endpoint
  exact (Nat.mul_le_mul_left 8 hsingle).trans (hbound m hm)

/-- At odd part `9` or `15`, the solvable and nonsolvable counts together give
the individual comparison with a twofold saving once `m ≥ 25025`. -/
theorem two_mul_g_le_g_two_pow_of_oddPart_nine_or_fifteen {n m : ℕ}
    (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hm : 25025 ≤ m)
    (hodd : oddPart n ∈ ({9, 15} : Finset ℕ)) :
    2 * g n ≤ g (2 ^ m) := by
  have hlt : n < 2 ^ m := hnm.lt_of_ne (fun h => by
    rw [h, oddPart_two_pow] at hodd
    simp at hodd)
  have hmem : n ∈ (Ico 1 (2 ^ m)).filter (fun k => oddPart k ∈ ({9, 15} : Finset ℕ)) :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨hn, hlt⟩, hodd⟩
  have hsingle (P : FiniteGrp.{0} → Prop) :
      gWith P n ≤ ∑ k ∈ Ico 1 (2 ^ m) with oddPart k ∈ ({9, 15} : Finset ℕ), gWith P k :=
    single_le_sum (fun _ _ => Nat.zero_le _) hmem
  have hsolvable := (Nat.mul_le_mul_left 8 (hsingle (fun G => Group.IsSolvable G))).trans
    (solvableNineFifteenBound_of_powerUpperBound powerUpperBound_finite_6144_endpoint m hm)
  have hnonsolvable := (Nat.mul_le_mul_left 4 (hsingle (fun G => ¬ Group.IsSolvable G))).trans
    (nonsolvableNineFifteenBound_of_powerUpperBound powerUpperBound_finite_6144_endpoint m
      ((by decide : max (25018 + 6) (max 132 (9 + 7)) ≤ 25025).trans hm))
  rw [g_eq_solvable_add_nonsolvable]
  omega

end Erdos1160

/-- info: 'Erdos1160.eight_mul_g_le_g_two_pow_of_small_prime_oddPart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.eight_mul_g_le_g_two_pow_of_small_prime_oddPart

/-- info: 'Erdos1160.two_mul_g_le_g_two_pow_of_oddPart_nine_or_fifteen' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.two_mul_g_le_g_two_pow_of_oddPart_nine_or_fifteen
