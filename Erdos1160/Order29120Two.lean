module

public import Erdos1160.Order29120Incidence

/-!
# The 65 Sylow two-subgroups at order 29120

The centralizer of each involution is a Sylow two-subgroup. It has
seven involutions, all central, and any two such Sylow subgroups with
a common nonidentity element coincide.
-/

@[expose] public section

open Finset Subgroup Erdos1160.CharacterRows
open scoped Classical

namespace Erdos1160.Order29120

variable {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]

private theorem central_involution (hG : Nat.card G = 29120) (hns : ¬ Group.IsSolvable G)
    (P : Sylow 2 G) : ∃ z : G, orderOf z = 2 ∧ centralizer ({z} : Set G) = P.toSubgroup := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨z, hz, hl⟩ := exists_central_involution P (by rw [two_card hG]; decide)
  exact ⟨z, hz, (eq_of_le_of_card_ge hl (by
    rw [involution_card hG hns hz, two_card hG])).symm⟩

private theorem commuting_fiber (hG : Nat.card G = 29120) (hns : ¬ Group.IsSolvable G)
    {P : Sylow 2 G} {x : G} (hx : x ∈ P) (hne : x ≠ 1) :
    commuting x = (elements G 2).filter fun y => centralizer ({y} : Set G) = P.toSubgroup := by
  obtain ⟨z, hz, he⟩ := central_involution hG hns P
  have eq (a : G) (ha : a ∈ P) (ha' : a ≠ 1) : commuting a = partners z := by
    have hc : a ∈ centralizer ({z} : Set G) := he ▸ ha
    exact commuting_eq hG hns (centralizer_remaining hG hns hz hc ha')
      (mem_commuting.mpr ⟨hz, hc⟩)
  ext y
  rw [mem_filter, mem_elements]
  constructor
  · intro hy
    have hy' := (mem_commuting.mp hy).1
    refine ⟨hy', (eq_of_le_of_card_ge ?_ (by
      rw [two_card hG, involution_card hG hns hy'])).symm⟩
    intro a ha
    by_cases ha' : a = 1
    · rw [ha']
      exact one_mem _
    have h := (eq x hx hne).trans (eq a ha ha').symm
    exact (mem_commuting.mp (h ▸ hy : y ∈ commuting a)).2
  · rintro ⟨hy, h⟩
    exact mem_commuting.mpr ⟨hy, by rw [h]; exact hx⟩

theorem two_intersection (hG : Nat.card G = 29120) (hns : ¬ Group.IsSolvable G)
    {P Q : Sylow 2 G} {x : G} (hx : x ∈ P) (hy : x ∈ Q) (hne : x ≠ 1) : P = Q := by
  obtain ⟨z, hz, he⟩ := central_involution hG hns P
  have h : z ∈ commuting x := mem_commuting.mpr ⟨hz, by rw [he]; exact hx⟩
  rw [commuting_fiber hG hns hy hne] at h
  exact Sylow.ext (he.symm.trans (mem_filter.mp h).2)

theorem two_count (hG : Nat.card G = 29120) (hns : ¬ Group.IsSolvable G) :
    Nat.card (Sylow 2 G) = 65 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fintype (Sylow 2 G) := Fintype.ofFinite _
  have hS (z : G) (hz : z ∈ elements G 2) : ∃ P : Sylow 2 G,
      centralizer ({z} : Set G) = P.toSubgroup := by
    have hc := involution_card hG hns (mem_elements.mp hz)
    have hp : IsPGroup 2 (centralizer ({z} : Set G)) := IsPGroup.of_card (n := 6) hc
    obtain ⟨P, hle⟩ := hp.exists_le_sylow
    exact ⟨P, eq_of_le_of_card_ge hle (by rw [hc, two_card hG])⟩
  choose! f hf using hS
  have hcard (P : Sylow 2 G) (_ : P ∈ univ) :
      ((elements G 2).filter fun z => f z = P).card = 7 := by
    obtain ⟨x, hx, he⟩ := central_involution hG hns P
    have hc : x ∈ centralizer ({x} : Set G) := mem_centralizer_singleton_iff.mpr rfl
    have hn : x ≠ 1 := by intro h; rw [h, orderOf_one] at hx; contradiction
    have hh := commuting_card hG hns (centralizer_remaining hG hns hx hc hn)
    have hm : x ∈ P.toSubgroup := he ▸ hc
    rw [commuting_fiber hG hns (P := P) hm hn] at hh
    refine Eq.trans (congrArg Finset.card ?_) hh
    ext y
    simp only [mem_filter]
    exact and_congr_right fun hy => by rw [hf y hy]; exact ⟨by rintro rfl; rfl, Sylow.ext⟩
  have he := card_eq_sum_card_fiberwise (s := elements G 2) (t := univ) (f := f)
    (fun _ _ => mem_univ _)
  rw [involutions hG hns, sum_const_nat hcard, card_univ, ← Nat.card_eq_fintype_card] at he
  omega

end Erdos1160.Order29120
