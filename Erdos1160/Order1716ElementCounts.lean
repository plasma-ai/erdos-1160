module

public import Erdos1160.PrimeSylowElements
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Involution counts at order 1716

If the Sylow eleven and thirteen subgroups have prime-order centralizers,
an involution has at least 143 conjugates. The elements of orders eleven,
thirteen, two, three, and one then exceed the group order.
-/

@[expose] public section

namespace Erdos1160

private theorem prime_not_dvd_involution_centralizer {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hp : ¬ 2 ∣ p)
    (hcard : ∀ P : Sylow p G, Nat.card P = p)
    (hC : ∀ P : Sylow p G, Nat.card (Subgroup.centralizer (P : Set G)) = p)
    {z : G} (hz : orderOf z = 2) : ¬ p ∣ Nat.card (Subgroup.centralizer ({z} : Set G)) := by
  intro hd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := Subgroup.centralizer ({z} : Set G)) p hd
  let y : G := x
  have hy : orderOf y = p := (Subgroup.orderOf_coe x).trans hx
  have hyP : IsPGroup p (Subgroup.zpowers y) := IsPGroup.of_card (n := 1) (by
    rw [Nat.card_zpowers, hy, pow_one])
  obtain ⟨P, hle⟩ := hyP.exists_le_sylow
  have hP : Subgroup.zpowers y = (P : Subgroup G) := by
    apply Subgroup.eq_of_le_of_card_ge hle
    rw [Nat.card_zpowers, hy, hcard P]
  have hzP : z ∈ Subgroup.centralizer (P : Set G) := by
    change z ∈ Subgroup.centralizer ((P : Subgroup G) : Set G)
    rw [← hP, Subgroup.zpowers_eq_closure, Subgroup.centralizer_closure]
    have hcomm := Subgroup.mem_centralizer_singleton_iff.mp x.property
    exact Subgroup.mem_centralizer_singleton_iff.mpr hcomm.symm
  have hzd := (Subgroup.centralizer (P : Set G)).orderOf_dvd_natCard hzP
  rw [hz, hC P] at hzd
  exact hp hzd

/-- At order 1716, the Sylow eleven and thirteen counts cannot both be large
when both families have prime-order centralizers. -/
theorem order1716_contradiction_of_large_sylow_counts
    {G : Type*} [Group G] [Finite G] (hG : Nat.card G = 1716)
    (h11 : Nat.card (Sylow 11 G) = 78) (h13 : Nat.card (Sylow 13 G) = 66)
    (hc11 : ∀ P : Sylow 11 G, Nat.card (Subgroup.centralizer (P : Set G)) = 11)
    (hc13 : ∀ P : Sylow 13 G, Nat.card (Subgroup.centralizer (P : Set G)) = 13) : False := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hp11 (P : Sylow 11 G) : Nat.card P = 11 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 156) hG (by decide)).1
  have hp13 (P : Sylow 13 G) : Nat.card P = 13 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 132) hG (by decide)).1
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hG]; decide)
  let C := Subgroup.centralizer ({z} : Set G)
  have hn11 : ¬ 11 ∣ Nat.card C :=
    prime_not_dvd_involution_centralizer (by decide) hp11 hc11 hz
  have hn13 : ¬ 13 ∣ Nat.card C :=
    prime_not_dvd_involution_centralizer (by decide) hp13 hc13 hz
  have hd13 : Nat.card C ∣ 13 * (11 * 12) := by
    change Nat.card C ∣ 1716
    rw [← hG]
    exact C.card_subgroup_dvd_card
  have hd11 : Nat.card C ∣ 11 * 12 :=
    ((Fact.out : Nat.Prime 13).coprime_iff_not_dvd.mpr hn13).symm.dvd_of_dvd_mul_left hd13
  have hd12 : Nat.card C ∣ 12 :=
    ((Fact.out : Nat.Prime 11).coprime_iff_not_dvd.mpr hn11).symm.dvd_of_dvd_mul_left hd11
  have hindex : 143 ≤ C.index := by
    have hcard : Nat.card C ≤ 12 := Nat.le_of_dvd (by decide) hd12
    have hprod := C.card_mul_index
    rw [hG] at hprod
    have hle : 1716 ≤ 12 * C.index := hprod ▸ Nat.mul_le_mul_right C.index hcard
    omega
  let A (n : ℕ) : Set G := {x | orderOf x = n}
  have ha11 : 780 ≤ (A 11).ncard := by
    rw [← Nat.card_coe_set_eq]
    have h := sylow_card_mul_pred_le_card_orderOf hp11
    rw [h11] at h
    exact h
  have ha13 : 792 ≤ (A 13).ncard := by
    rw [← Nat.card_coe_set_eq]
    have h := sylow_card_mul_pred_le_card_orderOf hp13
    rw [h13] at h
    exact h
  have ha2 : 143 ≤ (A 2).ncard := by
    change 143 ≤ (Subgroup.centralizer ({z} : Set G)).index at hindex
    rw [Subgroup.index_centralizer_eq_ncard] at hindex
    refine hindex.trans (Set.ncard_le_ncard ?_)
    intro x hx
    obtain ⟨a, rfl⟩ := isConj_iff.mp hx
    exact ((MulAut.conj a).orderOf_eq z).trans hz
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' (G := G) 3 (by rw [hG]; decide)
  have ha3 : 0 < (A 3).ncard := (Set.ncard_pos (A 3).toFinite).mpr ⟨w, hw⟩
  have ha1 : 0 < (A 1).ncard := (Set.ncard_pos (A 1).toFinite).mpr ⟨1, orderOf_one⟩
  have hd (m n : ℕ) (hne : m ≠ n) : Disjoint (A m) (A n) := by
    rw [Set.disjoint_left]
    intro x hx hy
    change orderOf x = m at hx
    change orderOf x = n at hy
    exact hne (hx.symm.trans hy)
  have hda : Disjoint (A 11) (A 13) := hd 11 13 (by decide)
  have hdb : Disjoint (A 11 ∪ A 13) (A 2) :=
    Set.disjoint_union_left.mpr ⟨hd 11 2 (by decide), hd 13 2 (by decide)⟩
  have hdc : Disjoint (A 11 ∪ A 13 ∪ A 2) (A 3) :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨hd 11 3 (by decide), hd 13 3 (by decide)⟩, hd 2 3 (by decide)⟩
  have hdd : Disjoint (A 11 ∪ A 13 ∪ A 2 ∪ A 3) (A 1) :=
    Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨Set.disjoint_union_left.mpr ⟨hd 11 1 (by decide), hd 13 1 (by decide)⟩,
        hd 2 1 (by decide)⟩, hd 3 1 (by decide)⟩
  have hsum := Set.ncard_le_card (A 11 ∪ A 13 ∪ A 2 ∪ A 3 ∪ A 1)
  rw [Set.ncard_union_eq hdd, Set.ncard_union_eq hdc, Set.ncard_union_eq hdb,
    Set.ncard_union_eq hda, hG] at hsum
  omega

end Erdos1160

/-- info: 'Erdos1160.order1716_contradiction_of_large_sylow_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1716_contradiction_of_large_sylow_counts
