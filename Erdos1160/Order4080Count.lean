module

public import Erdos1160.Order4080SylowTwo
public import Erdos1160.Order4080ProperNormal
public import Erdos1160.Order4080DegreeSeventeenCount
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# The group count at order 4080
-/

@[expose] public section

namespace Erdos1160

private theorem order4080_simple_not_solvable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 4080) : ¬ Group.IsSolvable G := by
  intro h
  have hcomm : ∀ a b : G, a * b = b * a := (IsSimpleGroup.comm_iff_isSolvable (G := G)).mpr h
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let P : Sylow 17 G := default
  have hP : Nat.card P = 17 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 240) hG (by decide)).1
  let : P.toSubgroup.Normal := Subgroup.normal_of_le_center (fun x _ => Subgroup.mem_center_iff.mpr (fun y => hcomm _ _))
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with hb | hb
  · rw [hb, Subgroup.card_bot] at hP
    contradiction
  · rw [hb, Subgroup.card_top, hG] at hP
    contradiction

/-- Every simple group at order 4080 admits the degree-seventeen marking. -/
theorem order4080_simple_index_seventeen (G : FiniteGrp.{0}) (hG : Nat.card G = 4080)
    (hs : IsSimpleGroup G) : ∃ H : Subgroup G, H.index = 17 := by
  let : IsSimpleGroup G := hs
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let P : Sylow 2 G := default
  exact ⟨Subgroup.normalizer (P : Set G), P.card_eq_index_normalizer.symm.trans
    (order4080_simple_sylow_two hG (order4080_simple_not_solvable hG))⟩

theorem gWith_order4080_simple_le : gWith (fun G => IsSimpleGroup G) 4080 ≤ 20922789888000 :=
  (Higman.gWith_le_of_order_cover (fun G hG hs => ⟨hs, order4080_simple_index_seventeen G hG hs⟩)).trans
    gWith_order4080_simple_index_seventeen_le

/-- The simple and nonsimple families together give an elementary bound for all order-4080 groups. -/
theorem g_order4080_le : g 4080 ≤ 20922789899408 := by
  let A := classesWith (fun G => ¬ IsSimpleGroup G) 4080
  let B := classesWith (fun G => IsSimpleGroup G) 4080
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 4080} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases hs : IsSimpleGroup G
    · exact Or.inr ⟨G, ⟨hG, hs⟩, rfl⟩
    · exact Or.inl ⟨G, ⟨hG, hs⟩, rfl⟩
  calc
    g 4080 ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 20922789899408 := Nat.add_le_add gWith_order4080_not_simple_le gWith_order4080_simple_le

theorem gWith_order4080_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 4080 ≤ 20922789899408 := by
  apply le_trans _ g_order4080_le
  apply Set.ncard_le_ncard _ (classes_finite 4080)
  rintro _ ⟨G, ⟨hG, _⟩, rfl⟩
  exact ⟨G, hG, rfl⟩

end Erdos1160
