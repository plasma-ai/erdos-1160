module

public import Erdos1160.Order3584DihedralLowRanks
public import Erdos1160.Order3584NormalSylow
public import Erdos1160.Order3584RankEightDihedral

import Erdos1160.DyadicThreeCarry
import Erdos1160.Order1536Count

/-!
# Counting groups of order 3584

The normal Sylow families use the order-512 group count. The mixed
family has a dihedral quotient with a binary kernel of rank six,
seven, or eight.
-/

@[expose] public section

namespace Erdos1160

open CategoryTheory GroupExtension

/-- The two dihedral kernel ranges cover all mixed Sylow groups of order 3584. -/
theorem gWith_order3584_mixed_le :
    gWith (fun E => ¬ HasNormalSylowTwo E ∧ ¬ HasNormalPrime 7 E) 3584 ≤
      4070503871923879936 := by
  let A := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧
    (6 ≤ Group.rank N ∧ Group.rank N ≤ 7) ∧
    (¬ HasNormalPrime 7 E ∧ Nonempty (GroupExtension N E (DihedralGroup 7)))) 3584
  let B := classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 8 ∧
    Nonempty (GroupExtension N E (DihedralGroup 7))) 3584
  have hcov : classesWith (fun E => ¬ HasNormalSylowTwo E ∧ ¬ HasNormalPrime 7 E) 3584 ⊆
      A ∪ B := by
    rintro _ ⟨E, ⟨hE, h2, h7⟩, rfl⟩
    obtain ⟨N, hN, hlo, hS⟩ := order3584_mixed_dihedral_extension E hE h2 h7
    have hhi : Group.rank N ≤ 8 := rank_le_of_card_two_pow N (a := 8) hN
    by_cases hr : Group.rank N = 8
    · exact Or.inr ⟨E, ⟨hE, N, hN, hr, hS⟩, rfl⟩
    · exact Or.inl ⟨E, ⟨hE, N, hN, ⟨hlo, by omega⟩, h7, hS⟩, rfl⟩
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcov
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le A B
    _ ≤ _ := Nat.add_le_add gWith_order3584_dihedral_rank_six_seven_le
      gWith_order3584_dihedral_rank_eight_le

/-- The order-3584 count in terms of the order-512 count. -/
theorem order3584_le : g 3584 ≤ 570 * g 512 + 4070503871923879936 := by
  let A := classesWith (HasNormalPrime 7) 3584
  let B := classesWith HasNormalSylowTwo 3584
  let C := classesWith (fun E => ¬ HasNormalSylowTwo E ∧ ¬ HasNormalPrime 7 E) 3584
  have hcover : cls '' {E : FiniteGrp.{0} | Nat.card E = 3584} ⊆ A ∪ (B ∪ C) := by
    rintro _ ⟨E, hE, rfl⟩
    by_cases h7 : HasNormalPrime 7 E
    · exact Or.inl ⟨E, ⟨hE, h7⟩, rfl⟩
    by_cases h2 : HasNormalSylowTwo E
    · exact Or.inr (Or.inl ⟨E, ⟨hE, h2⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨E, ⟨hE, h2, h7⟩, rfl⟩)
  have hA : A.ncard ≤ 512 * g 512 := normal_sylow_seven_3584_le
  have hB : B.ncard ≤ 58 * g 512 := normal_sylow_two_3584_le
  have hC : C.ncard ≤ 4070503871923879936 := gWith_order3584_mixed_le
  calc
    _ ≤ (A ∪ (B ∪ C)).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union ((classesWith_finite _ _).union (classesWith_finite _ _)))
    _ ≤ A.ncard + (B.ncard + C.ncard) := (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_left (Set.ncard_union_le _ _) _)
    _ ≤ 512 * g 512 + (58 * g 512 + 4070503871923879936) :=
      Nat.add_le_add hA (Nat.add_le_add hB hC)
    _ = _ := by omega

private theorem order512_le_two_pow48 : g 512 ≤ 2 ^ 48 := by
  have h := (two_mul_g_two_pow_le_g_three_mul_two_pow (a := 9) (by decide)).trans order1536_le_two_pow49
  change 2 * g 512 ≤ 562949953421312 at h
  change g 512 ≤ 281474976710656
  omega

/-- At most 4,230,944,608,648,953,856 classes have order 3584. -/
theorem order3584_count_le : g 3584 ≤ 4230944608648953856 := by
  calc
    _ ≤ 570 * g 512 + 4070503871923879936 := order3584_le
    _ ≤ 570 * 2 ^ 48 + 4070503871923879936 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ order512_le_two_pow48) _
    _ = _ := by decide +kernel

end Erdos1160

/--
info: 'Erdos1160.order3584_count_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order3584_count_le
