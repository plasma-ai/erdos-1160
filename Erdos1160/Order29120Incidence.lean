module

public import Erdos1160.Order29120Pairs

/-!
# Involutions commuting with a given element at order 29120

Each involution commutes with 63 nonidentity elements. For each of
the at most 4095 possible elements, the involutions commuting with it
are among the seven possible partners of any one of them. Equality in
the resulting double count implies that they are all the partners.
-/

@[expose] public section

open Finset Subgroup
open scoped Classical

namespace Erdos1160.Order29120

private theorem count_incidence {α β : Type} (s : Finset α) (t : Finset β)
    (R : α → β → Prop) [∀ a b, Decidable (R a b)]
    (hs : s.card ≤ 4095) (ht : t.card = 455)
    (hcol : ∀ b ∈ t, (s.filter fun a => R a b).card = 63)
    (hrow : ∀ a ∈ s, (t.filter (R a)).card ≤ 7) :
    ∀ a ∈ s, (t.filter (R a)).card = 7 := by
  have hsum : (∑ a ∈ s, (t.filter (R a)).card) =
      ∑ b ∈ t, (s.filter fun a => R a b).card := by
    simp only [card_filter]
    exact sum_comm
  rw [sum_const_nat hcol, ht] at hsum
  intro a ha
  by_contra hn
  have hlt : (∑ a ∈ s, (t.filter (R a)).card) < ∑ _ ∈ s, 7 :=
    sum_lt_sum hrow ⟨a, ha, lt_of_le_of_ne (hrow a ha) hn⟩
  rw [hsum, sum_const, smul_eq_mul] at hlt
  omega

variable {G : Type} [Group G] [Fintype G]

noncomputable def commuting (x : G) : Finset G :=
  (elements G 2).filter fun z => x ∈ centralizer ({z} : Set G)

theorem mem_commuting {x z : G} :
    z ∈ commuting x ↔ orderOf z = 2 ∧ x ∈ centralizer ({z} : Set G) := by
  simp only [commuting, mem_filter, mem_elements]

omit [Fintype G] in
private theorem no_odd_order {x : G} (hx : orderOf x ∣ 64) : orderOf x ∉ oddOrders := by
  intro h
  have hd : ∀ p ∈ oddOrders, ¬ p ∣ (64 : ℕ) := by unfold oddOrders; decide
  exact hd _ h hx

variable [IsSimpleGroup G]

theorem centralizer_remaining (hG : Nat.card G = 29120) (hns : ¬ Group.IsSolvable G)
    {z x : G} (hz : orderOf z = 2) (hx : x ∈ centralizer ({z} : Set G)) (hne : x ≠ 1) :
    x ∈ remaining G := by
  have hd := (centralizer ({z} : Set G)).orderOf_dvd_natCard hx
  rw [involution_card hG hns hz] at hd
  exact mem_remaining.mpr ⟨hne, no_odd_order hd⟩

private theorem centralizer_size (hG : Nat.card G = 29120) (hns : ¬ Group.IsSolvable G)
    {z : G} (hz : z ∈ elements G 2) :
    ((remaining G).filter fun x => x ∈ centralizer ({z} : Set G)).card = 63 := by
  let C := centralizer ({z} : Set G)
  have hf : (remaining G).filter (fun x => x ∈ C) =
      (univ.filter fun x : G => x ∈ C).erase 1 := by
    ext x
    simp only [mem_filter, mem_erase, mem_univ, true_and]
    exact ⟨fun h => ⟨(mem_remaining.mp h.1).1, h.2⟩, fun h =>
      ⟨centralizer_remaining hG hns (mem_elements.mp hz) h.2 h.1, h.2⟩⟩
  have hc : Nat.card {x : G // x ∈ C} = 64 := involution_card hG hns (mem_elements.mp hz)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
  rw [hf, card_erase_of_mem (by simp), hc]

private theorem subset_partners (hG : Nat.card G = 29120) (hns : ¬ Group.IsSolvable G)
    {x z : G} (hx : x ∈ remaining G) (hz : z ∈ commuting x) :
    commuting x ⊆ partners z := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let C := centralizer ({x} : Set G)
  have hex {p t : ℕ} [Fact p.Prime] (h : PrimeData G p t) (hp : p ∈ oddOrders) :
      ¬ p ∣ Nat.card C := by
    intro hd
    rcases (Nat.dvd_prime (Fact.out : p.Prime)).mp (h.dvd (z := x) hd) with he | he
    · exact (mem_remaining.mp hx).1 (orderOf_eq_one_iff.mp he)
    · exact (mem_remaining.mp hx).2 (he ▸ hp)
  have hmem (y : G) (hy : y ∈ commuting x) : y ∈ C :=
    mem_centralizer_singleton_iff.mpr
      (mem_centralizer_singleton_iff.mp (mem_commuting.mp hy).2).symm
  intro y hy
  refine mem_filter.mpr ⟨(mem_filter.mp hy).1, ?_⟩
  intro hp
  have hd := C.orderOf_dvd_natCard (C.mul_mem (hmem z hz) (hmem y hy))
  simp only [oddOrders, mem_insert, mem_singleton] at hp
  rcases hp with hp | hp | hp
  · exact hex (five hG hns) (by simp [oddOrders]) (hp ▸ hd)
  · exact hex (seven hG hns) (by simp [oddOrders]) (hp ▸ hd)
  · exact hex (thirteen hG hns) (by simp [oddOrders]) (hp ▸ hd)

theorem commuting_card (hG : Nat.card G = 29120) (hns : ¬ Group.IsSolvable G)
    {x : G} (hx : x ∈ remaining G) : (commuting x).card = 7 := by
  obtain ⟨hs, ht⟩ := counts hG hns
  refine count_incidence (remaining G) (elements G 2) (fun x z => x ∈ centralizer ({z} : Set G))
    hs (involutions hG hns) (fun _ => centralizer_size hG hns) ?_ _ hx
  intro y hy
  change (commuting y).card ≤ 7
  rcases (commuting y).eq_empty_or_nonempty with h | ⟨z, hz⟩
  · simp [h]
  exact (card_le_card (subset_partners hG hns hy hz)).trans (ht z (mem_filter.mp hz).1)

theorem commuting_eq (hG : Nat.card G = 29120) (hns : ¬ Group.IsSolvable G)
    {x z : G} (hx : x ∈ remaining G) (hz : z ∈ commuting x) :
    commuting x = partners z := by
  apply Finset.eq_of_subset_of_card_le (subset_partners hG hns hx hz)
  rw [commuting_card hG hns hx]
  exact (counts hG hns).2 z (mem_filter.mp hz).1

end Erdos1160.Order29120
