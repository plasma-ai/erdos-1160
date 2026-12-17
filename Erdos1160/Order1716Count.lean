module

public import Erdos1160.NormalPrime

import Erdos1160.Order1716ElementCounts
import all Erdos1160.Order1716Sylow
import Erdos1160.OrderOneHundredThirtyTwo
import Erdos1160.PrimeTimesSmaller

/-!
# Groups of order 1716

Every group of order 1716 has a normal subgroup of order thirteen. If the
normal subgroup of order eleven comes first, lift the Sylow thirteen
subgroup of its quotient through a normal subgroup of order 143.
-/

@[expose] public section

namespace Erdos1160

private theorem order1716_normal_thirteen_over_eleven (G : FiniteGrp.{0})
    [Fact (Nat.Prime 13)] (hG : Nat.card G = 1716) (h : HasNormalPrime 11 G) :
    HasNormalPrime 13 G := by
  obtain ⟨L, hLn, hL⟩ := h
  let : L.Normal := hLn
  have hQ : Nat.card (G ⧸ L) = 156 := by
    rw [← L.index_eq_card, L.index_eq_card_div, hG, hL]
  obtain ⟨T, hTn, hT⟩ := exists_normal_prime_of_card_mul_of_lt (G := G ⧸ L)
    (p := 13) (m := 12) (by decide) (by decide) (by decide) hQ
  let K := T.comap (QuotientGroup.mk' L)
  let : K.Normal := hTn.comap _
  have hidx : K.index = 12 := by
    rw [T.index_comap_of_surjective (QuotientGroup.mk'_surjective L),
      T.index_eq_card_div, hQ, hT]
  have hK : Nat.card K = 143 := by
    have he := K.card_mul_index
    rw [hidx, hG] at he
    omega
  have hT' := exists_normal_prime_of_card_mul_of_lt (G := K) (p := 13) (m := 11)
    (by decide) (by decide) (by decide) hK
  exact lift_normal_prime_sylow K (by rw [hK]; decide +kernel) hT'

/-- Every order-1716 group has a normal subgroup of order thirteen. -/
theorem order1716_normal_thirteen (G : FiniteGrp.{0}) (hG : Nat.card G = 1716) :
    HasNormalPrime 13 G := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  rcases order1716_sylow_cases G hG with h11 | h13 | ⟨h11, h13, hc11, hc13⟩
  · exact order1716_normal_thirteen_over_eleven G hG h11
  · exact h13
  · exact (order1716_contradiction_of_large_sylow_counts hG h11 h13 hc11 hc13).elim

/-- There are at most 12,936 isomorphism classes of groups of order 1716. -/
theorem g_order1716_le : g 1716 ≤ 12936 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have horders : {G : FiniteGrp.{0} | Nat.card G = 1716} =
      {G : FiniteGrp.{0} | Nat.card G = 1716 ∧ HasNormalPrime 13 G} := by
    ext G
    exact ⟨fun h => ⟨h, order1716_normal_thirteen G h⟩, And.left⟩
  calc
    g 1716 = gWith (HasNormalPrime 13) 1716 := by
      unfold g gWith
      rw [horders]
    _ ≤ 132 * g 132 := normal_prime_classes_le 13 132 (by decide)
    _ ≤ 12936 := Nat.mul_le_mul_left _ g_one_hundred_thirty_two_le

end Erdos1160

/-- info: 'Erdos1160.g_order1716_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order1716_le
