module

public import Erdos1160.Order672KernelDescent
public import Erdos1160.Order672KleinCount
public import Erdos1160.Order672PrimeCounts
public import Erdos1160.Order672Sylow

/-!
# Groups of order 672
-/

@[expose] public section

namespace Erdos1160

/-- There are at most 1,004,183,008 isomorphism classes of groups of order 672. -/
theorem g_order672_le : g 672 ≤ 1004183008 := by
  let A := classesWith (HasNormalPrime 7) 672
  let B := classesWith (HasNormalPrime 2) 672
  let C := classesWith (HasNormalPrime 3) 672
  let D := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4 ∧
    Nonempty (N ≃* Multiplicative (ZMod 2 × ZMod 2))) 672
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 672} ⊆ ((A ∪ B) ∪ C) ∪ D := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases hnorm : HasNormalPrime 7 G
    · exact Or.inl (Or.inl (Or.inl ⟨G, ⟨hG, hnorm⟩, rfl⟩))
    obtain ⟨f, hK⟩ := order672_sylow_seven_action hG hnorm
    rcases order672_small_normal_kernel_cases G f.ker hK with h | h | h
    · exact Or.inl (Or.inl (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩))
    · exact Or.inl (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  calc
    _ ≤ (((A ∪ B) ∪ C) ∪ D).ncard := Set.ncard_le_ncard hcover
      ((((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _)).union
        (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard + C.ncard + D.ncard := (Set.ncard_union_le _ _).trans
      (Nat.add_le_add_right ((Set.ncard_union_le _ _).trans
        (Nat.add_le_add_right (Set.ncard_union_le _ _) _)) _)
    _ ≤ 1004183008 := Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add gWith_order672_normal_seven_le gWith_order672_normal_two_le)
        gWith_order672_normal_three_le) gWith_order672_normal_klein_le

end Erdos1160

/-- info: 'Erdos1160.g_order672_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order672_le
