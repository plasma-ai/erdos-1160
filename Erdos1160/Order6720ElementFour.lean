module

public import Erdos1160.Order6720Primary
import Erdos1160.Order1680SimpleNormalizers
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

public section

open Subgroup

namespace Erdos1160.Order6720

/-- A centralizing five-element forces the given element to lie in a Sylow
five centralizer, which has order five. -/
theorem five_not_dvd_centralizer {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 6720) (x : G) (hx : ¬orderOf x ∣ 5) :
    ¬5 ∣ Nat.card (centralizer ({x} : Set G)) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro h
  obtain ⟨y,hy⟩ := exists_prime_orderOf_dvd_card' (G := centralizer ({x} : Set G)) 5 h
  let R := zpowers (y : G)
  have hR : Nat.card R = 5 := (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe y).trans hy)
  let P : Sylow 5 G := Sylow.ofCard R (by rw [hR,hg]; decide +kernel)
  have hmem : x ∈ centralizer (P : Set G) := by
    change x ∈ centralizer (zpowers (y : G) : Set G)
    rw [zpowers_eq_closure,centralizer_closure]
    exact mem_centralizer_singleton_iff.mpr (mem_centralizer_singleton_iff.mp y.property).symm
  apply hx
  rw [← (primary_elements hg).2.1 P]
  exact (centralizer (P : Set G)).orderOf_dvd_natCard hmem

/-- The full automorphism group of a Sylow five subgroup occurs as
a quotient of its normalizer. A lift of a generator yields an element of order four. -/
theorem exists_order_four {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hg : Nat.card G = 6720) : ∃ x : G, orderOf x = 4 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P : Sylow 5 G := default
  have hP : Nat.card P = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1344) hg (by decide)).1
  let : IsCyclic P := isCyclic_of_prime_card hP
  let : IsCyclic (MulAut P) := (IsCyclic.mulAutMulEquiv P).isCyclic.mpr
    (by rw [hP]; exact ZMod.isCyclic_units_prime (by decide))
  let f := P.toSubgroup.normalizerMonoidHom
  obtain ⟨hm,_,_⟩ := order1680_prime_sylow_centralizer_arithmetic (nonsolvable hg) P hP
  rw [(primary_elements hg).2.1 P,(odd_normalizers hg).1 P] at hm
  change 5*Nat.card f.range=20 at hm
  have hsize : Nat.card f.range = 4 := by omega
  obtain ⟨y,hy⟩ := (isCyclic_iff_exists_orderOf_eq_natCard (α := f.range)).mp inferInstance
  obtain ⟨v,hv⟩ := y.property
  have hdiv := orderOf_map_dvd f v
  rw [hv,Subgroup.orderOf_coe y,hy,hsize] at hdiv
  have hd : 4 ∣ orderOf (v : G) := by rwa [Subgroup.orderOf_coe]
  exact ⟨(v : G) ^ (orderOf (v : G) / 4),orderOf_pow_orderOf_div (Nat.ne_of_gt (orderOf_pos _)) hd⟩

end Erdos1160.Order6720

/-- info: 'Erdos1160.Order6720.exists_order_four' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Order6720.exists_order_four
