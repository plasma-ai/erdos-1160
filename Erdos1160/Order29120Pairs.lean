module

public import Erdos1160.Order29120Sylow

/-!
# Counting products of two involutions at order 29120

The three odd primes account for at least 25024 elements and
203840 ordered pairs of involutions. Conjugacy gives the same
number of remaining pairs for each first factor.
-/

@[expose] public section

open Finset Subgroup
open scoped Classical

namespace Erdos1160.Order29120

variable {G : Type} [Group G] [Fintype G]

noncomputable def elements (G : Type) [Group G] [Fintype G] (p : ℕ) : Finset G :=
  univ.filter fun x => orderOf x = p

theorem mem_elements {p : ℕ} {x : G} : x ∈ elements G p ↔ orderOf x = p := by
  simp [elements]

noncomputable def oddOrders : Finset ℕ := {5, 7, 13}

noncomputable def remaining (G : Type) [Group G] [Fintype G] : Finset G :=
  (univ.filter fun x : G => orderOf x ∉ oddOrders).erase 1

theorem mem_remaining {x : G} :
    x ∈ remaining G ↔ x ≠ 1 ∧ orderOf x ∉ oddOrders := by
  simp [remaining]

noncomputable def partners (z : G) : Finset G :=
  (elements G 2).filter fun y => orderOf (z * y) ∉ oddOrders

omit [Fintype G] in
private theorem class_iff {z : G} (hz : orderOf z = 2)
    (hall : ∀ y : G, orderOf y = 2 → IsConj z y) (x : G) :
    x ∈ (ConjClasses.mk z).carrier ↔ orderOf x = 2 := by
  rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
  refine ⟨fun h => ?_, fun h => (hall x h).symm⟩
  obtain ⟨g, hg⟩ := isConj_iff.mp h.symm
  rw [← hg]
  exact ((MulAut.conj g).orderOf_eq z).trans hz

private theorem card_elements {p t : ℕ} [Fact p.Prime] (h : PrimeData G p t)
    (hG : Nat.card G = 29120) : 29120 / (p * t) * (p - 1) ≤ (elements G p).card := by
  have hc := h.elements hG
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
  exact hc

private theorem pair_count {p t : ℕ} [Fact p.Prime] (h : PrimeData G p t)
    (hp : 2 < p) (ht : 2 ∣ t) {z : G} (hz : orderOf z = 2)
    (hall : ∀ y : G, orderOf y = 2 → IsConj z y) :
    ((elements G 2 ×ˢ elements G 2).filter fun a => orderOf (a.1 * a.2) = p).card =
      (elements G p).card * p := by
  let S := elements G 2 ×ˢ elements G 2
  have he (x : G) (hx : x ∈ elements G p) :
      (S.filter fun a => a.1 * a.2 = x).card = p := by
    have hv := h.products hp ht hall (mem_elements.mp hx)
    rw [MonoidAlgebra.classMulCoeff_eq (z := x) ConjClasses.mem_carrier_mk] at hv
    let C := (ConjClasses.mk z).carrier
    change Nat.card {a : G × G // a.1 ∈ C ∧ a.2 ∈ C ∧ a.1 * a.2 = x} = p at hv
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hv
    refine Eq.trans (congrArg Finset.card ?_) hv
    ext a
    simp only [mem_filter, S, mem_product, mem_elements, mem_univ, true_and, C, class_iff hz hall,
      and_assoc]
  have hs := sum_card_fiberwise_eq_card_filter S (elements G p) (fun a => a.1 * a.2)
  simp only [mem_elements] at hs
  exact hs.symm.trans (sum_const_nat he)

private theorem card_product_filter {α β : Type} (s : Finset α) (t : Finset β)
    (f : α → β → Prop) [∀ a b, Decidable (f a b)] :
    ((s ×ˢ t).filter fun a => f a.1 a.2).card = ∑ a ∈ s, (t.filter (f a)).card := by
  simp only [card_filter, sum_product]

private theorem partners_eq {z w : G} (hw : IsConj z w) :
    (partners z).card = (partners w).card := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hw
  let e := MulAut.conj g
  have hf : e z = w := hg
  have he (x : G) : e x ∈ partners w ↔ x ∈ partners z := by
    rw [← hf]
    simp only [partners, mem_filter, mem_elements, ← map_mul, e.orderOf_eq]
  exact card_bij (fun x _ => e x) (fun x hx => (he x).mpr hx)
    (fun _ _ _ _ h => e.injective h) (by
      intro y hy
      obtain ⟨x, rfl⟩ := e.surjective y
      exact ⟨x, (he x).mp hy, rfl⟩)

variable [IsSimpleGroup G]

theorem involutions (hG : Nat.card G = 29120) (hns : ¬ Group.IsSolvable G) :
    (elements G 2).card = 455 := by
  obtain ⟨z, hz, hc, hall⟩ := involution_class hG hns
  have hm := ConjClasses.nat_card_carrier_mul_card_centralizer z
  rw [hG, hc] at hm
  have hf : (elements G 2).card = Nat.card (ConjClasses.mk z).carrier := by
    change _ = Nat.card {x : G // x ∈ (ConjClasses.mk z).carrier}
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext x
    simp [mem_elements, class_iff hz hall]
  omega

theorem counts (hG : Nat.card G = 29120) (hns : ¬ Group.IsSolvable G) :
    (remaining G).card ≤ 4095 ∧ ∀ z ∈ elements G 2, (partners z).card ≤ 7 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have a := card_elements (five hG hns) hG
  have b := card_elements (seven hG hns) hG
  have c := card_elements (thirteen hG hns) hG
  have hsum {α : Type} (s : Finset α) (f : α → ℕ) :
      (s.filter fun x => f x = 5).card + (s.filter fun x => f x = 7).card +
        (s.filter fun x => f x = 13).card + (s.filter fun x => f x ∉ oddOrders).card = s.card := by
    have h := sum_card_fiberwise_eq_card_filter s oddOrders f
    simp only [oddOrders, sum_insert (by decide : 5 ∉ ({7, 13} : Finset ℕ)),
      sum_insert (by decide : 7 ∉ ({13} : Finset ℕ)), sum_singleton, ← add_assoc] at h
    rw [h]
    exact card_filter_add_card_filter_not _
  constructor
  · have he := hsum (univ : Finset G) orderOf
    rw [card_univ, ← Nat.card_eq_fintype_card, hG] at he
    unfold elements at a b c
    unfold remaining
    rw [card_erase_of_mem (by simp [oddOrders])]
    omega
  · intro z hz
    obtain ⟨w, hw, _, hall⟩ := involution_class hG hns
    have he := hsum (elements G 2 ×ˢ elements G 2) (fun a => orderOf (a.1 * a.2))
    have hs := card_product_filter (elements G 2) (elements G 2)
      (fun u v => orderOf (u * v) ∉ oddOrders)
    have hconst : (∑ u ∈ elements G 2, (partners u).card) =
        (elements G 2).card * (partners z).card := by
      exact sum_const_nat fun u hu => partners_eq
        ((hall u (mem_elements.mp hu)).symm.trans (hall z (mem_elements.mp hz)))
    rw [pair_count (five hG hns) (by decide) (by decide) hw hall,
      pair_count (seven hG hns) (by decide) (by decide) hw hall,
      pair_count (thirteen hG hns) (by decide) (by decide) hw hall, hs, card_product] at he
    unfold partners at hconst
    rw [hconst, involutions hG hns] at he
    unfold partners
    omega

end Erdos1160.Order29120
