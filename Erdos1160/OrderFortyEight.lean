module

public import Erdos1160.NormalPrime
public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.OrderFortyEightSylow
public import Erdos1160.SymmetricFourCentralExtension

/-!
# Counting groups of order forty-eight by normal Sylow subgroups

The normal Sylow two contribution counts only groups outside the normal
Sylow three family. The remaining groups have a symmetric quotient with
kernel of order two.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- The two split families and four possible symmetric extensions bound the
number of isomorphism classes at order forty-eight. -/
theorem g_forty_eight_le_split_counts :
    g 48 ≤ gWith HasNormalThree 48 +
      gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 48 + 4 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let A := classesWith HasNormalThree 48
  let B := classesWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 48
  let C := classesWith HasSymmetricFourQuotientWithKernelTwo 48
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 48} ⊆ (A ∪ B) ∪ C := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order_forty_eight_sylow_cases hG with h | ⟨H, hN, hH⟩ | h
    · exact Or.inl (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · have hpow : Nat.card H = 2 ^ (Nat.card G).factorization 2 := by
        rw [hG, hH]
        decide +kernel
      by_cases hthree : HasNormalThree G
      · exact Or.inl (Or.inl ⟨G, ⟨hG, hthree⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨G, ⟨hG, ⟨Sylow.ofCard H hpow, hN⟩, hthree⟩, rfl⟩)
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hfin : ((A ∪ B) ∪ C).Finite :=
    ((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _)
  have hC : C.ncard ≤ 4 := symmetric_four_quotient_classes_le
  change (cls '' {G : FiniteGrp.{0} | Nat.card G = 48}).ncard ≤ A.ncard + B.ncard + 4
  calc
    _ ≤ ((A ∪ B) ∪ C).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ (A ∪ B).ncard + C.ncard := Set.ncard_union_le _ _
    _ ≤ A.ncard + B.ncard + 4 := Nat.add_le_add (Set.ncard_union_le _ _) hC

/-- info: 'Erdos1160.g_forty_eight_le_split_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_forty_eight_le_split_counts

end Erdos1160
