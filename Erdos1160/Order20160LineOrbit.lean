module

public import Erdos1160.SharedPrimeSquareIntersection

import Mathlib.GroupTheory.GroupAction.Quotient
import all Erdos1160.Order7200LineFlags
import all Erdos1160.PrimeSquareLineMultiplicity

/-! # Conjugate subgroups of order three inside a Sylow subgroup -/

@[expose] public section

open Subgroup MulAction Finset
open Erdos1160.SeedThirteen.Order7200 Erdos1160.PrimeSquareLineGraph

namespace Erdos1160.Order20160

local instance threeOrbit : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

attribute [local instance] subgroupConj

set_option maxHeartbeats 3600000

theorem line_orbit {G : Type} [Group G] [Finite G] {L : Subgroup G}
    (hG : ∀ Q : Sylow 3 G, Nat.card Q = 3 ^ 2) (hL : Nat.card L = 3)
    (P : Sylow 3 G) (hLP : L ≤ P.toSubgroup) {d r : ℕ}
    (hd : Nat.card (Lines L) = d) (hr : Nat.card (Sylow 3 (normalizer (L : Set G))) = r) :
    ∃ k ≤ 4, d * r = Nat.card (Sylow 3 G) * k ∧
      (k = 4 → ∀ z ∈ P, z ≠ (1 : G) → zpowers z ∈ orbit G L) ∧
      (k = 2 → ∃ z : G, orderOf z = 3 ∧ zpowers z ∉ orbit G L) := by
  classical
  let := Fintype.ofFinite (Lines L)
  let := Fintype.ofFinite (Sylow 3 G)
  let col (Q : Sylow 3 G) := Finset.univ.filter fun x : Lines L => lineMem L x Q
  let row (x : Lines L) := Finset.univ.filter fun Q : Sylow 3 G => lineMem L x Q
  let k := (col P).card
  have hcol (Q : Sylow 3 G) : (col Q).card = k := by
    obtain ⟨g, hg⟩ := exists_smul_eq G Q P
    let e := (MulAction.toPerm g : Equiv.Perm (Lines L)).subtypeEquiv
      (p := fun x => lineMem L x Q) (q := fun x => lineMem L x P)
      (fun x => hg ▸ (lineMem_smul g x Q).symm)
    simpa [col, k, Fintype.card_subtype] using Fintype.card_congr e
  have hrow (x : Lines L) : (row x).card = r := by
    simpa [row, Nat.card_eq_fintype_card, Fintype.card_subtype] using row_card P hLP hG hr x
  have hflags : d * r = Nat.card (Sylow 3 G) * k := calc
    _ = ∑ x : Lines L, (row x).card := by
      simp only [hrow, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      rw [← Nat.card_eq_fintype_card, hd]
    _ = ∑ Q : Sylow 3 G, (col Q).card := by
      simp only [row, col, Finset.card_filter]
      exact Finset.sum_comm
    _ = _ := by simp [hcol, Nat.card_eq_fintype_card]
  let := Fintype.ofFinite G
  let points (H : Subgroup G) := (univ.filter fun z : G => z ∈ H).erase 1
  have hpoints (H : Subgroup G) : (points H).card = Nat.card H - 1 := by
    unfold points
    rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, H.one_mem⟩)]
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hgen (x : Lines L) (z : G) (hz : z ∈ points x.val) : zpowers z = x.val := by
    obtain ⟨hne, hmem⟩ := mem_erase.mp hz
    have hm := (mem_filter.mp hmem).2
    have ho := ((Nat.dvd_prime Nat.prime_three).mp
      ((x.val.orderOf_dvd_natCard hm).trans (card_line hL x).dvd)).resolve_left
        (fun he => hne (orderOf_eq_one_iff.mp he))
    exact eq_of_le_of_card_ge (zpowers_le.mpr hm) (by rw [Nat.card_zpowers, ho, card_line hL x])
  let T := (col P).biUnion (fun x => points x.val)
  have hdis : (col P : Set _).PairwiseDisjoint (fun x : Lines L => points x.val) := by
    intro x _ y _ hne
    exact Finset.disjoint_left.mpr fun z hx hy =>
      hne (Subtype.ext ((hgen x z hx).symm.trans (hgen y z hy)))
  have hsub : T ⊆ points P.toSubgroup := by
    intro z hz
    obtain ⟨x, hx, hzx⟩ := mem_biUnion.mp hz
    obtain ⟨hne, hm⟩ := mem_erase.mp hzx
    have hle : x.val ≤ P.toSubgroup := (mem_filter.mp hx).2
    exact mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, hle (mem_filter.mp hm).2⟩⟩
  have hT : T.card = k * 2 := by
    unfold T
    rw [card_biUnion hdis]
    simp only [hpoints, card_line hL, sum_const, smul_eq_mul, hcol P]
  have hp : (points P.toSubgroup).card = 8 := by rw [hpoints, hG]; rfl
  have ht := Finset.card_le_card hsub
  refine ⟨k, by omega, hflags, ?_, ?_⟩
  · intro hk z hz hne
    have he : T = points P.toSubgroup := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hz' : z ∈ T := he ▸ mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, hz⟩⟩
    obtain ⟨x, _, hx⟩ := mem_biUnion.mp hz'
    rw [hgen x z hx]
    exact x.property
  intro hk
  have hnc : ¬ IsCyclic P := by
    intro hcyc
    have hle : (col P).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      have hx' : x.val ≤ P.toSubgroup := (mem_filter.mp hx).2
      have hy' : y.val ≤ P.toSubgroup := (mem_filter.mp hy).2
      have he : x.val.subgroupOf P.toSubgroup = y.val.subgroupOf P.toSubgroup := by
        apply IsCyclic.subgroup_eq_iff_card_eq.mpr
        rw [Nat.card_congr (subgroupOfEquivOfLe hx').toEquiv,
          Nat.card_congr (subgroupOfEquivOfLe hy').toEquiv, card_line hL, card_line hL]
      have hm := congrArg (Subgroup.map P.toSubgroup.subtype) he
      rw [map_subgroupOf_eq_of_le hx', map_subgroupOf_eq_of_le hy'] at hm
      exact Subtype.ext hm
    rw [hcol] at hle
    omega
  obtain ⟨z, hz, hz'⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show T.card < (points P.toSubgroup).card by omega)
  obtain ⟨hne, hm⟩ := mem_erase.mp hz
  have hPz : z ∈ P := (mem_filter.mp hm).2
  have hd' := P.toSubgroup.orderOf_dvd_natCard hPz
  rw [hG] at hd'
  have h9 : orderOf z ≠ 9 := by
    intro he
    apply hnc
    exact isCyclic_of_orderOf_eq_card (⟨z, hPz⟩ : P)
      ((orderOf_coe (⟨z, hPz⟩ : P)).symm.trans (he.trans (hG P).symm))
  have ho : orderOf z = 3 :=
    (by decide : ∀ n ∈ (9 : ℕ).divisors, n ≠ 1 → n ≠ 9 → n = 3) _
      (Nat.mem_divisors.mpr ⟨hd', by decide⟩) (fun h => hne (orderOf_eq_one_iff.mp h)) h9
  refine ⟨z, ho, fun he => hz' ?_⟩
  exact mem_biUnion.mpr ⟨⟨zpowers z, he⟩, mem_filter.mpr ⟨mem_univ _, zpowers_le.mpr hPz⟩,
    mem_erase.mpr ⟨hne, mem_filter.mpr ⟨mem_univ _, mem_zpowers _⟩⟩⟩

end Erdos1160.Order20160
