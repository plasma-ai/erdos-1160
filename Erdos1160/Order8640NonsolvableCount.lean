module

public import Erdos1160.Order8640PointedCounts
public import Erdos1160.Order8640FortyCounts

/-! # The nonsolvable groups of order 8640 -/

@[expose] public section

open Subgroup

namespace Erdos1160

open Order8640 in
theorem gWith_order8640_simple_le : gWith (fun G => IsSimpleGroup G) 8640 ≤ 2098052455527643461650983937756683840 := by
  let p := classesWith (Pointed 16) 8640
  let q := classesWith (Pointed 36) 8640
  let r := classesWith FortySmall 8640
  let s := classesWith FortyFree 8640
  have hp := classesWith_finite (Pointed 16) 8640
  have hq := classesWith_finite (Pointed 36) 8640
  have hr := classesWith_finite FortySmall 8640
  have hs := classesWith_finite FortyFree 8640
  have hcov : classesWith (fun G => IsSimpleGroup G) 8640 ⊆ (p ∪ q) ∪ (r ∪ s) := by
    rintro _ ⟨G,⟨hG,hsi⟩,rfl⟩
    let : IsSimpleGroup G := hsi
    have hn : ¬ Group.IsSolvable G := by
      intro h
      let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
      have hh := IsSimpleGroup.prime_card (α := G)
      rw [hG] at hh
      have he := (Nat.dvd_prime hh).mp (by decide : 2 ∣ 8640)
      omega
    let P : Sylow 5 G := default
    rcases maximal_cases hG hn P with ⟨H,hm,hN,hi | hi⟩ | ⟨hm,h40⟩
    · exact Or.inl (Or.inl ⟨G,⟨hG,hsi,hn,P,H,hm,hN,hi⟩,rfl⟩)
    · exact Or.inl (Or.inr ⟨G,⟨hG,hsi,hn,P,H,hm,hN,hi⟩,rfl⟩)
    · have hw : ∃ H : Subgroup G, Nat.card H = 40 ∧ IsCoatom H := ⟨_,h40,hm⟩
      rcases small_or_index_forty_five hG with he | he
      · exact Or.inr (Or.inl ⟨G,⟨hG,hsi,hw,he⟩,rfl⟩)
      · exact Or.inr (Or.inr ⟨G,⟨hG,hsi,hw,he⟩,rfl⟩)
  have h := (Set.ncard_le_ncard hcov ((hp.union hq).union (hr.union hs))).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add (Set.ncard_union_le p q) (Set.ncard_union_le r s)))
  exact h.trans (Nat.add_le_add (Nat.add_le_add pointed16_count pointed36_count)
    (Nat.add_le_add forty_small_count forty_free_count))

theorem SeedFourteen.nonsolvable_order8640_le :
    gWith (fun G => ¬ Group.IsSolvable G) 8640 ≤ 2098052472022429500519751621066393531 :=
  nonsolvable_le_simple_add_8640.trans (Nat.add_le_add_right gWith_order8640_simple_le _)

end Erdos1160

#print axioms Erdos1160.SeedFourteen.nonsolvable_order8640_le
