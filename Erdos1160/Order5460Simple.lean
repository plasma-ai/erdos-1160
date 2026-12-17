module

public import Erdos1160.Order5460PrimeCentralizers
public import Erdos1160.Order1680PrimaryCount

/-! # No nonabelian simple group has order 5460 -/

@[expose] public section

namespace Erdos1160

theorem false_of_order5460_simple {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 5460) (hns : ¬ Group.IsSolvable G) : False := by
  classical
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let A (p : ℕ) : Set G := {x | p ∣ orderOf x}
  have h5 := Order5460.five_centralizers hG hns
  obtain ⟨hr13, hc13⟩ := Order5460.thirteen_centralizers hG hns
  have hp5 (P : Sylow 5 G) : Nat.card (P : Subgroup G) = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1092) hG (by decide)).1
  have hp13 (P : Sylow 13 G) : Nat.card (P : Subgroup G) = 13 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 420) hG (by decide)).1
  have ha5 : 2184 ≤ (A 5).ncard := by
    rcases h5 with ⟨hr, hc⟩ | ⟨hr, hc⟩
    · have h := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf (p := 5) (m := 1092) (c := 6)
          hG (by decide) hc
      rwa [hr] at h
    · have h := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf (p := 5) (m := 1092) (c := 1)
          hG (by decide) hc
      rwa [hr] at h
  have ha7 : 1560 ≤ (A 7).ncard := by
    rcases Order5460.seven_centralizers hG hns with ⟨hr, hc⟩ | ⟨hr, hc⟩
    · have h := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf (p := 7) (m := 780) (c := 5)
          hG (by decide) hc
      rw [hr] at h
      exact (by decide : 1560 ≤ 2340).trans h
    · have h := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf (p := 7) (m := 780) (c := 1)
          hG (by decide) hc
      rwa [hr] at h
  have ha13 : 2520 ≤ (A 13).ncard := by
    have h := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf (p := 13) (m := 420) (c := 2)
      hG (by decide) hc13
    rwa [hr13] at h
  have hd57 : Disjoint (A 5) (A 7) := by
    rw [Set.disjoint_left]
    intro x hx5 hx7
    obtain ⟨P, h⟩ := exists_sylow_centralizer_dvd_of_dvd_orderOf hp5 hx5 hx7
    rcases h5 with ⟨_, hc⟩ | ⟨_, hc⟩ <;> rw [hc] at h <;> omega
  have hd13 (q : ℕ) (hq : ¬ q ∣ 26) : Disjoint (A q) (A 13) := by
    rw [Set.disjoint_left]
    intro x hxq hx13
    obtain ⟨P, h⟩ := exists_sylow_centralizer_dvd_of_dvd_orderOf hp13 hx13 hxq
    exact hq (hc13 P ▸ h)
  have hd : Disjoint (A 5 ∪ A 7) (A 13) :=
    disjoint_sup_left.mpr ⟨hd13 5 (by decide), hd13 7 (by decide)⟩
  have h := Set.ncard_le_card ((A 5 ∪ A 7) ∪ A 13)
  rw [Set.ncard_union_eq hd, Set.ncard_union_eq hd57, hG] at h
  omega

theorem gWith_order5460_nonabelian_simple_eq_zero :
    gWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) 5460 = 0 := by
  have h : classesWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) 5460 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨G, ⟨hG, hs, hn⟩, _⟩
    let : IsSimpleGroup G := hs
    apply false_of_order5460_simple hG
    intro hsol
    exact hn ⟨⟨(IsSimpleGroup.comm_iff_isSolvable (G := G)).mpr hsol⟩⟩
  change (classesWith _ _).ncard = 0
  rw [h, Set.ncard_empty]

end Erdos1160
