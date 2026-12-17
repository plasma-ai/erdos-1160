module

public import Erdos1160.OrderFortyEightSylow
import Erdos1160.SelfCentralizingOddHall
import Erdos1160.SymmetricFourKleinComplement
import Mathlib.GroupTheory.Complement

/-!
# A normal two-subgroup at order forty-eight

The centralizer of a normal subgroup of order three has a characteristic
Sylow two subgroup. In the symmetric quotient case, the preimage of the
normal Klein four subgroup has order eight.
-/

@[expose] public section

namespace Erdos1160

private theorem exists_normal_two_subgroup_of_normal_three {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 48) (T : Subgroup G) [T.Normal] (hT : Nat.card T = 3) :
    ∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 8 ∨ Nat.card N = 16) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : IsCyclic T := isCyclic_of_prime_card hT
  let f := MulAut.conjNormal (H := T)
  let C := Subgroup.centralizer (T : Set G)
  have hAut : Nat.card (MulAut T) = 2 := by rw [IsCyclic.card_mulAut, hT]; decide
  have hdiv : Nat.card f.range ∣ 2 := hAut ▸ f.range.card_subgroup_dvd_card
  have hprod := Subgroup.card_ker_mul_card_range f
  change Nat.card (MulAut.conjNormal (H := T)).ker * Nat.card f.range = Nat.card G at hprod
  rw [conjNormal_ker_eq_centralizer, hG] at hprod
  have hC : Nat.card C = 24 ∨ Nat.card C = 48 := by
    change Nat.card C * Nat.card f.range = 48 at hprod
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h | h <;> rw [h] at hprod <;> omega
  have hTC : T ≤ C := Subgroup.le_centralizer T
  let T' := T.subgroupOf C
  have hT' : Nat.card T' = 3 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hTC).toEquiv).trans hT
  have hZ : T' ≤ Subgroup.center C := by
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact Subtype.ext ((Subgroup.mem_centralizer_iff.mp y.property) x hx).symm
  let R : Sylow 2 C := Classical.choice inferInstance
  have hR : (Nat.card R = 8 ∨ Nat.card R = 16) ∧ R.index = 3 := by
    rcases hC with h | h
    · obtain ⟨hR, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul R (a := 3) (k := 3) h (by decide)
      exact ⟨Or.inl hR, hi⟩
    · obtain ⟨hR, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul R (a := 4) (k := 3) h (by decide)
      exact ⟨Or.inr hR, hi⟩
  have hcomp : T'.IsComplement' (R : Subgroup C) := by
    apply Subgroup.isComplement'_of_coprime
    · rw [hT', mul_comm, ← hR.2]
      exact R.card_mul_index
    · rw [hT']
      rcases hR.1 with h | h <;> rw [h] <;> decide
  have hRn : (R : Subgroup C).Normal := Subgroup.normalizer_eq_top_iff.mp (top_unique (by
    rw [← hcomp.sup_eq_top]
    exact sup_le (hZ.trans (Subgroup.center_le_normalizer _)) Subgroup.le_normalizer))
  let : (R : Subgroup C).Characteristic := R.characteristic_of_normal hRn
  let N := (R : Subgroup C).map C.subtype
  have hN : Nat.card N = Nat.card R := Subgroup.card_map_of_injective C.subtype_injective
  exact ⟨N, inferInstance, hN ▸ hR.1⟩

/-- Every group of order forty-eight has a normal subgroup of order eight
or sixteen. -/
theorem exists_normal_eight_or_sixteen_of_card_forty_eight {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 48) : ∃ N : Subgroup G, N.Normal ∧ (Nat.card N = 8 ∨ Nat.card N = 16) := by
  rcases order_forty_eight_sylow_cases hG with ⟨T, hTn, hT⟩ | ⟨N, hNn, hN⟩ | ⟨f, hf, _⟩
  · let : T.Normal := hTn
    exact exists_normal_two_subgroup_of_normal_three hG T hT
  · exact ⟨N, hNn, Or.inr hN⟩
  · let N := symmetricFourKlein.comap f
    have hS : Nat.card (Equiv.Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; decide
    have hI := symmetricFourKlein.card_mul_index
    rw [symmetric_four_klein_card, hS] at hI
    have hN := N.card_mul_index
    rw [show N.index = symmetricFourKlein.index from symmetricFourKlein.index_comap_of_surjective hf,
      hG] at hN
    have hI' : symmetricFourKlein.index = 6 := by omega
    rw [hI'] at hN
    exact ⟨N, symmetric_four_klein_normal.comap f, Or.inl (by omega)⟩

/-- info: 'Erdos1160.exists_normal_eight_or_sixteen_of_card_forty_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_normal_eight_or_sixteen_of_card_forty_eight

end Erdos1160
