module

public import Erdos1160.OrderThirty
public import Erdos1160.OrderTwelveCharacteristic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Tauto

/-!
# Normal subgroups at order sixty

A proper normal subgroup whose order is divisible by five contains a
characteristic Sylow five subgroup. The other nontrivial normal subgroup
orders either yield a quotient with a normal Sylow five subgroup or contain
a smaller characteristic subgroup that yields such a quotient.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem exists_normal_five_of_card_proper_five_multiple {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 5 ∨ Nat.card G = 10 ∨ Nat.card G = 15 ∨
      Nat.card G = 20 ∨ Nat.card G = 30) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 5 := by
  rcases hG with h | h | h | h | h
  · exact exists_normal_prime_of_card_mul_of_lt Nat.prime_five (m := 1) (by decide) (by decide) h
  · exact exists_normal_prime_of_card_mul_of_lt Nat.prime_five (m := 2) (by decide) (by decide) h
  · exact exists_normal_prime_of_card_mul_of_lt Nat.prime_five (m := 3) (by decide) (by decide) h
  · exact exists_normal_prime_of_card_mul_of_lt Nat.prime_five (m := 4) (by decide) (by decide) h
  · exact exists_normal_five_of_card_thirty h

private theorem card_map_subtype {G : Type*} [Group G] (N : Subgroup G) (P : Subgroup N) :
    Nat.card (P.map N.subtype) = Nat.card P :=
  (Nat.card_congr (P.equivMapOfInjective N.subtype Subtype.val_injective).toEquiv).symm

private theorem normal_five_of_normal_subgroup_of_card_proper_five_multiple
    {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hN : Nat.card N = 5 ∨ Nat.card N = 10 ∨ Nat.card N = 15 ∨
      Nat.card N = 20 ∨ Nat.card N = 30) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 5 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨P, hPnormal, hP⟩ := exists_normal_five_of_card_proper_five_multiple hN
  let S : Sylow 5 N := Sylow.ofCard P (by
    rw [hP]
    rcases hN with h | h | h | h | h <;> rw [h] <;> decide +kernel)
  let : P.Characteristic := S.characteristic_of_normal hPnormal
  exact ⟨P.map N.subtype, inferInstance, (card_map_subtype N P).trans hP⟩

private theorem normal_five_of_small_normal_subgroup {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 60) (N : Subgroup G) [N.Normal]
    (hN : Nat.card N = 2 ∨ Nat.card N = 3 ∨ Nat.card N = 4) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 5 := by
  have hquot : Nat.card (G ⧸ N) = 15 ∨ Nat.card (G ⧸ N) = 20 ∨ Nat.card (G ⧸ N) = 30 := by
    rw [← N.index_eq_card, N.index_eq_card_div, hG]
    rcases hN with h | h | h <;> rw [h] <;> decide
  obtain ⟨T, hTnormal, hT⟩ := exists_normal_five_of_card_proper_five_multiple (Or.inr (Or.inr hquot))
  let K := T.comap (QuotientGroup.mk' N)
  let : K.Normal := hTnormal.comap _
  have hidx : K.index = Nat.card (G ⧸ N) / 5 := by
    rw [T.index_comap_of_surjective (QuotientGroup.mk'_surjective N), T.index_eq_card_div, hT]
  have hK := K.card_mul_index
  rw [hidx, hG] at hK
  apply normal_five_of_normal_subgroup_of_card_proper_five_multiple K
  rcases hquot with h | h | h <;> rw [h] at hK <;> omega

private theorem exists_characteristic_three_of_card_six {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 6) : ∃ R : Subgroup G, R.Characteristic ∧ Nat.card R = 3 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨R, hRn, hR⟩ := exists_normal_prime_of_card_mul_of_lt Nat.prime_three
    (m := 2) (by decide) (by decide) hG
  let S : Sylow 3 G := Sylow.ofCard R (by rw [hR, hG]; decide +kernel)
  exact ⟨R, S.characteristic_of_normal hRn, hR⟩

/-- A group of order sixty without a normal subgroup of order five is simple. -/
theorem isSimpleGroup_of_no_normal_five_of_card_sixty {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 60) (h : ¬ ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 5) :
    IsSimpleGroup G := by
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; decide)
  constructor
  intro N hNnormal
  have hdiv : Nat.card N ∈ Nat.divisors 60 :=
    Nat.mem_divisors.mpr ⟨hG ▸ N.card_subgroup_dvd_card, by decide⟩
  rw [show Nat.divisors 60 = {1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60} by decide +kernel] at hdiv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv
  have hcases : Nat.card N = 1 ∨ Nat.card N = 60 ∨
      (Nat.card N = 2 ∨ Nat.card N = 3 ∨ Nat.card N = 4) ∨
      (Nat.card N = 5 ∨ Nat.card N = 10 ∨ Nat.card N = 15 ∨
        Nat.card N = 20 ∨ Nat.card N = 30) ∨ Nat.card N = 6 ∨ Nat.card N = 12 := by tauto
  rcases hcases with hN | hN | hN | hN | hN | hN
  · exact Or.inl (N.eq_bot_of_card_eq hN)
  · exact Or.inr (Subgroup.eq_of_le_of_card_ge le_top (by rw [Subgroup.card_top, hG, hN]))
  · exact (h (normal_five_of_small_normal_subgroup hG N hN)).elim
  · exact (h (normal_five_of_normal_subgroup_of_card_proper_five_multiple N hN)).elim
  · obtain ⟨R, hRc, hR⟩ := exists_characteristic_three_of_card_six hN
    let : (R.map N.subtype).Normal := inferInstance
    have hcard := (card_map_subtype N R).trans hR
    exact (h (normal_five_of_small_normal_subgroup hG (R.map N.subtype)
      (Or.inr (Or.inl hcard)))).elim
  · obtain ⟨R, hRc, hR⟩ := exists_characteristic_three_or_four_of_card_twelve hN
    let : (R.map N.subtype).Normal := inferInstance
    have hcard := (card_map_subtype N R)
    exact (h (normal_five_of_small_normal_subgroup hG (R.map N.subtype)
      (Or.inr (hcard ▸ hR)))).elim

end Erdos1160

/-- info: 'Erdos1160.isSimpleGroup_of_no_normal_five_of_card_sixty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isSimpleGroup_of_no_normal_five_of_card_sixty
