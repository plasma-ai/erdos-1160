module

public import Erdos1160.Order1920SolvableCoreCount
public import Erdos1160.Order1920NormalOddPrime
public import Erdos1160.Order1920Nonsolvable

/-!
# Counting groups of order 1920
-/

@[expose] public section

namespace Erdos1160

/-- The normal odd prime, remaining solvable, and nonsolvable counts give
at most 37,979,840,541,296 isomorphism classes of order 1920. -/
theorem g_order1920_le : g 1920 ≤ 37979840541296 := by
  let A (G : FiniteGrp.{0}) := HasNormalPrime 3 G ∨ HasNormalPrime 5 G
  let B (G : FiniteGrp.{0}) := Group.IsSolvable G ∧ ¬ HasNormalPrime 3 G ∧ ¬ HasNormalPrime 5 G
  have hcover : classesWith (fun G => Group.IsSolvable G) 1920 ⊆
      classesWith A 1920 ∪ classesWith B 1920 := by
    rintro _ ⟨G, ⟨hG, hs⟩, rfl⟩
    by_cases h : A G
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, hs, fun h3 => h (Or.inl h3), fun h5 => h (Or.inr h5)⟩, rfl⟩
  have hsolv : gWith (fun G => Group.IsSolvable G) 1920 ≤ 127974155904 + 34235503922160 := by
    calc
      _ ≤ (classesWith A 1920 ∪ classesWith B 1920).ncard :=
        Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
      _ ≤ gWith A 1920 + gWith B 1920 := Set.ncard_union_le _ _
      _ ≤ _ := Nat.add_le_add gWith_order1920_normal_odd_prime_le
        gWith_order1920_solvable_no_normal_odd_prime_le
  rw [g_eq_solvable_add_nonsolvable]
  exact Nat.add_le_add hsolv gWith_order1920_nonsolvable_le

/-- This single order uses less than the allocated exponent-11 budget. -/
theorem g_order1920_le_two_pow46 : g 1920 ≤ 2 ^ 46 :=
  g_order1920_le.trans (by decide)

end Erdos1160

/-- info: 'Erdos1160.g_order1920_le_two_pow46' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order1920_le_two_pow46
