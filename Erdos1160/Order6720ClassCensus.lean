module

public import Erdos1160.Order6720LocalInvolutions
public import Erdos1160.Order6720ClassBudget
import all Erdos1160.Order1040InvolutionIncidence

@[expose] public section

open Finset Subgroup
open scoped BigOperators

namespace Erdos1160.Order6720

/-- The involutions centralizing a subgroup of order seven occupy two conjugacy classes. -/
theorem seven_involution_class_census {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 6720) (hcap : ({x : G | orderOf x ∣ 64} : Set G).ncard ≤ 256)
    (P : Sylow 7 G) (hN : Nat.card (normalizer (P : Set G)) = 56)
    (hc : Nat.card (centralizer (P : Set G)) = 28)
    (hfour : ∀ x : G, orderOf x = 4 → ¬ 7 ∣ Nat.card (centralizer ({x} : Set G)))
    (hfive : ∀ x : G, orderOf x = 2 → ¬ 5 ∣ Nat.card (centralizer ({x} : Set G)))
    (hsmall : ∀ H : Subgroup G, H ≠ ⊤ → 15 < H.index) :
    ∃ a b : G, orderOf a = 2 ∧ orderOf b = 2 ∧
      Nat.card (centralizer ({a} : Set G)) = 56 ∧ Nat.card (centralizer ({b} : Set G)) = 224 ∧
      ∀ t : G, orderOf t = 2 → 7 ∣ Nat.card (centralizer ({t} : Set G)) → IsConj a t ∨ IsConj b t := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fintype G := Fintype.ofFinite G
  let T : Finset G := univ.filter fun x => orderOf x = 2 ∧ x ∈ centralizer (P : Set G)
  let U := T.image conjugatesOf
  let k (c : Set G) := (T.filter fun x => conjugatesOf x = c).card
  let m (c : Set G) := c.ncard
  have hT (x : G) : x ∈ T ↔ orderOf x = 2 ∧ x ∈ centralizer (P : Set G) := by simp [T]
  have hsize : T.card = 3 := by
    have hh := three_local_involutions hG P hc hfour
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hh
    exact hh
  have hsum : ∑ c ∈ U, k c = 3 := (card_eq_sum_card_image conjugatesOf T).symm.trans hsize
  have hdis : (U : Set (Set G)).PairwiseDisjoint (fun c => c.toFinset) := by
    rintro c hc d hd hne
    obtain ⟨a, _, rfl⟩ := mem_image.mp hc
    obtain ⟨b, _, rfl⟩ := mem_image.mp hd
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have ha : x ∈ conjugatesOf a := Set.mem_toFinset.mp hx
    have hb : x ∈ conjugatesOf b := Set.mem_toFinset.mp hy
    change IsConj a x at ha
    change IsConj b x at hb
    exact hne (ha.trans hb.symm).conjugatesOf_eq
  have hm : ∑ c ∈ U, m c ≤ 256 := by
    let V := ({x : G | orderOf x ∣ 64} : Set G).toFinset
    have hsub : (U.biUnion fun c => c.toFinset) ⊆ V := by
      intro x hx
      obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hx
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hc
      have hx' : x ∈ conjugatesOf a := Set.mem_toFinset.mp hxc
      change IsConj a x at hx'
      apply Set.mem_toFinset.mpr
      change orderOf x ∣ 64
      rw [order1040_conj_orderOf hx', ((hT a).mp ha).1]
      decide
    calc
      _ = ∑ c ∈ U, c.toFinset.card := sum_congr rfl fun c _ => Set.ncard_eq_toFinset_card' _
      _ = (U.biUnion fun c => c.toFinset).card := (card_biUnion hdis).symm
      _ ≤ V.card := card_le_card hsub
      _ ≤ 256 := (Set.ncard_eq_toFinset_card' ({x : G | orderOf x ∣ 64} : Set G)).symm.le.trans hcap
  have hprod (t : G) : Nat.card (centralizer ({t} : Set G)) * m (conjugatesOf t) = 6720 := by
    have h := (centralizer ({t} : Set G)).card_mul_index.trans hG
    rwa [index_centralizer_eq_ncard] at h
  have hrow (c : Set G) (hcu : c ∈ U) :
      (k c = 1 ∧ m c = 120) ∨ (k c = 2 ∧ (m c = 30 ∨ m c = 240)) := by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hcu
    have hkt : k (conjugatesOf t) =
        Nat.card {x : G // IsConj t x ∧ x ∈ centralizer (P : Set G)} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      apply congrArg Finset.card
      ext x
      simp only [mem_filter, mem_univ, true_and, hT]
      constructor
      · rintro ⟨⟨_, hx⟩, he⟩
        exact ⟨isConj_iff_conjugatesOf_eq.mpr he.symm, hx⟩
      · rintro ⟨he, hx⟩
        exact ⟨⟨(order1040_conj_orderOf he).trans ((hT t).mp ht).1, hx⟩, he.conjugatesOf_eq.symm⟩
    have hkpos : 0 < k (conjugatesOf t) := Finset.card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, rfl⟩⟩
    have hkle : k (conjugatesOf t) ≤ 3 := (card_le_card (filter_subset _ T)).trans_eq hsize
    have hp := hprod t
    rcases local_involution_centralizer_cases hG P hN t (hfive t ((hT t).mp ht).1) hsmall
        _ hkt hkpos hkle with ⟨hk, hct⟩ | ⟨hk, hct | hct⟩
    · rw [hct] at hp
      exact Or.inl ⟨hk, by omega⟩
    · rw [hct] at hp
      exact Or.inr ⟨hk, Or.inr (by omega)⟩
    · rw [hct] at hp
      exact Or.inr ⟨hk, Or.inl (by omega)⟩
  obtain ⟨a, ha, b, hb, hma, hmb, hcover⟩ := two_classes_of_incidence_budget U k m hsum hm hrow
  obtain ⟨a, haT, rfl⟩ := mem_image.mp ha
  obtain ⟨b, hbT, rfl⟩ := mem_image.mp hb
  have hpa := hprod a
  have hpb := hprod b
  rw [hma] at hpa
  rw [hmb] at hpb
  refine ⟨a, b, ((hT a).mp haT).1, ((hT b).mp hbT).1, by omega, by omega, ?_⟩
  intro t ht hd
  obtain ⟨x, hx, hxP⟩ := local_class_of_seven_dvd hG P t hd
  have hxT : x ∈ T := (hT x).mpr ⟨(order1040_conj_orderOf hx).trans ht, hxP⟩
  rcases hcover _ (mem_image_of_mem conjugatesOf hxT) with h | h
  · exact Or.inl ((isConj_iff_conjugatesOf_eq.mpr h.symm).trans hx.symm)
  · exact Or.inr ((isConj_iff_conjugatesOf_eq.mpr h.symm).trans hx.symm)

end Erdos1160.Order6720
