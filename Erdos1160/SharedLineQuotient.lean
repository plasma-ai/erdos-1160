module

public import Erdos1160.PrimeSquareDegree
public import Erdos1160.NormalPrime
import Erdos1160.OrderTwoHundredSixtyFourCore
import Erdos1160.Order264SharpFor792
import Erdos1160.OrderThreeHundredNinetySix
import Erdos1160.OrderFiveHundredTwentyEightSylow
import all Erdos1160.Order3696SmallEleven

/-!
# Normalizers of intersections of Sylow subgroups of prime-square order

Two distinct Sylow subgroups of order `p²` sharing a line normalize it.
In its normalizer modulo the line their images are distinct Sylow
subgroups of order `p`. A normal Sylow subgroup in that quotient is
therefore impossible.
-/

@[expose] public section

open Subgroup Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160.SharedLine

theorem quotient {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (hP : ∀ T : Sylow p G, Nat.card T = p ^ 2) (P Q : Sylow p G) (hne : P ≠ Q)
    (hR : Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = p) :
    let R := P.toSubgroup ⊓ Q.toSubgroup
    let H := normalizer (R : Set G)
    ∃ X : FiniteGrp.{0}, Nat.card X = Nat.card H / p ∧ ¬ HasNormalPrime p X := by
  let R := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (R : Set G)
  let D := R.subgroupOf H
  let : D.Normal := (normal_subgroupOf_iff_le_normalizer le_normalizer).mpr le_rfl
  have hD : Nat.card D = p :=
    (Nat.card_congr (subgroupOfEquivOfLe le_normalizer).toEquiv).trans hR
  have hsize := D.card_eq_card_quotient_mul_card_subgroup
  rw [hD] at hsize
  have hp := (Fact.out : p.Prime).pos
  refine ⟨FiniteGrp.of (H ⧸ D), ?_, ?_⟩
  · change Nat.card (H ⧸ D) = Nat.card H / p
    rw [hsize, Nat.mul_div_cancel _ hp]
  rintro ⟨K, hn, hk⟩
  change Subgroup (H ⧸ D) at K
  have hK : Nat.card K = p := hk
  let L := K.comap (QuotientGroup.mk' D)
  have hL : Nat.card L = p ^ 2 := by
    have hi : L.index = K.index := K.index_comap_of_surjective (QuotientGroup.mk'_surjective D)
    have h := L.card_mul_index
    rw [hi, hsize, ← K.card_mul_index, hK] at h
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero K.index_ne_zero_of_finite)
    rw [h, pow_two]
    ac_rfl
  have hle (T : Sylow p G) (hRT : R ≤ T) : T.toSubgroup ≤ H := by
    let : IsMulCommutative T := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) (hP T)
    exact (le_centralizer_iff.mp (hRT.trans T.le_centralizer)).trans (centralizer_le_normalizer _)
  have hPH := hle P inf_le_left
  have hQH := hle Q inf_le_right
  let A := P.subtype hPH
  have hA : Nat.card A = p ^ 2 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans (hP P)
  let T : Sylow p H := Sylow.ofCard L (hL.trans (hA.symm.trans A.card_eq_multiplicity))
  let : Unique (Sylow p H) := T.unique_of_normal (hn.comap _)
  exact hne (Sylow.subtype_injective (Subsingleton.elim A (Q.subtype hQH)))

def elevenOrders : Finset ℕ := {132, 264, 396, 528, 924}

theorem normal_eleven (G : FiniteGrp.{0}) (h : Nat.card G ∈ elevenOrders) :
    HasNormalPrime 11 G := by
  simp only [elevenOrders, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h | h | h | h
  · exact exists_normal_eleven_of_card_one_hundred_thirty_two G h
  · exact order_two_hundred_sixty_four_has_normal_eleven G h
  · exact order_three_hundred_ninety_six_has_normal_eleven G h
  · exact has_normal_eleven_of_card_five_hundred_twenty_eight G h
  · exact order924_normal_eleven G h

end Erdos1160.SharedLine

/-- info: 'Erdos1160.SharedLine.quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SharedLine.quotient

/-- info: 'Erdos1160.SharedLine.normal_eleven' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SharedLine.normal_eleven
