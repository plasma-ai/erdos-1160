module

public import Erdos1160.Order16380OddCentralizers
public import Erdos1160.SeedFourteenLastProperRows
import Erdos1160.Order1680PrimaryCount

public section

open Subgroup

namespace Erdos1160.Order16380

/-- Primary elements, involutions and a Sylow three subgroup exceed the group order. -/
theorem false_of_simple {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 16380) (hns : ¬ Group.IsSolvable G) : False := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let A (p : ℕ) : Set G := {x | p ∣ orderOf x}
  have h5 := five_centralizers hG hns
  have h7 := seven_centralizers hG hns
  have hp5 (P : Sylow 5 G) : Nat.card P = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 3276) hG (by decide)).1
  have hp13 (P : Sylow 13 G) : Nat.card P = 13 := (thirteen hG hns P).1
  have ha5 : 6552 ≤ (A 5).ncard := by
    rcases h5 with ⟨hr, hc⟩ | ⟨hr, hc⟩
    · have h := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf (p := 5) (m := 3276) (c := 13) hG (by decide) hc
      rwa [hr] at h
    · have h := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf (p := 5) (m := 3276) (c := 3) hG (by decide) hc
      rwa [hr] at h
  have ha7 : 4680 ≤ (A 7).ncard := by
    rcases h7 with ⟨hr, hc⟩ | ⟨hr, hc⟩
    · have h := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf (p := 7) (m := 2340) (c := 3) hG (by decide) hc
      rwa [hr] at h
    · have h := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf (p := 7) (m := 2340) (c := 1) hG (by decide) hc
      rw [hr] at h
      exact (by decide : 4680 ≤ 7020).trans h
  have ha13 : 5040 ≤ (A 13).ncard := by
    have h := sylow_card_mul_pred_mul_le_ncard_dvd_orderOf (p := 13) (m := 1260) (c := 4)
      hG (by decide) (thirteen_centralizer hG hns)
    rwa [(thirteen hG hns default).2.1] at h
  have hd57 : Disjoint (A 5) (A 7) := by
    rw [Set.disjoint_left]
    intro x hx5 hx7
    obtain ⟨P, h⟩ := exists_sylow_centralizer_dvd_of_dvd_orderOf hp5 hx5 hx7
    rcases h5 with ⟨_,hc⟩ | ⟨_,hc⟩ <;> rw [hc] at h <;> omega
  have hd13 (q : ℕ) (hq : ¬ q ∣ 52) : Disjoint (A q) (A 13) := by
    rw [Set.disjoint_left]
    intro x hxq hx13
    obtain ⟨P, h⟩ := exists_sylow_centralizer_dvd_of_dvd_orderOf hp13 hx13 hxq
    exact hq (thirteen_centralizer hG hns P ▸ h)
  have hd : Disjoint (A 5 ∪ A 7) (A 13) :=
    disjoint_sup_left.mpr ⟨hd13 5 (by decide), hd13 7 (by decide)⟩
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hG]; decide)
  let B := conjugatesOf t
  have htB (x : G) (hx : x ∈ B) : orderOf x = 2 := by
    obtain ⟨g, rfl⟩ := isConj_iff.mp hx
    exact ((MulAut.conj g).orderOf_eq t).trans ht
  have hB : 105 ≤ B.ncard := by
    let C := centralizer ({t} : Set G)
    have hl := Nat.le_of_dvd (by decide : 0 < 156) (involution_centralizer_dvd hG hns ht)
    have hh := Nat.mul_le_mul_right C.index hl
    change Nat.card C * C.index ≤ 156 * C.index at hh
    rw [C.card_mul_index, hG, show C.index = B.ncard from index_centralizer_eq_ncard t] at hh
    omega
  let Q : Sylow 3 G := default
  have hQ : Nat.card Q = 9 := (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 1820) hG (by decide)).1
  have hQB : Disjoint (Q : Set G) B := by
    rw [Set.disjoint_left]
    intro x hx hb
    have h := Q.toSubgroup.orderOf_dvd_natCard hx
    rw [hQ, htB x hb] at h
    exact (by decide : ¬ 2 ∣ 9) h
  have hother (q : ℕ) (h9 : ¬ q ∣ 9) (h2 : ¬ q ∣ 2) : Disjoint (A q) ((Q : Set G) ∪ B) := by
    rw [Set.disjoint_left]
    intro x hx hb
    rcases hb with h | h
    · exact h9 (hx.trans (hQ ▸ Q.toSubgroup.orderOf_dvd_natCard h))
    · exact h2 (htB x h ▸ hx)
  have hdall : Disjoint ((A 5 ∪ A 7) ∪ A 13) ((Q : Set G) ∪ B) :=
    disjoint_sup_left.mpr ⟨disjoint_sup_left.mpr
      ⟨hother 5 (by decide) (by decide), hother 7 (by decide) (by decide)⟩, hother 13 (by decide) (by decide)⟩
  have h := Set.ncard_le_card (((A 5 ∪ A 7) ∪ A 13) ∪ ((Q : Set G) ∪ B))
  rw [Set.ncard_union_eq hdall, Set.ncard_union_eq hd, Set.ncard_union_eq hd57, Set.ncard_union_eq hQB,
    show (Q : Set G).ncard = 9 from hQ, hG] at h
  omega

end Erdos1160.Order16380

namespace Erdos1160.SeedFourteen

theorem nonsolvable_le_16380 : gWith (fun G => ¬ Group.IsSolvable G) 16380 ≤ 34604168 := by
  have hz : {G : FiniteGrp.{0} | Nat.card G = 16380 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hg, hi⟩
    let : IsSimpleGroup G := hi
    apply Order16380.false_of_simple hg
    intro hs
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hs)
    have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
    rw [hg] at hp
    have h := (Nat.dvd_prime hp).mp (by decide : 2 ∣ 16380)
    omega
  simpa [gWith, hz] using nonsolvable_remaining_proper_16380

end Erdos1160.SeedFourteen
