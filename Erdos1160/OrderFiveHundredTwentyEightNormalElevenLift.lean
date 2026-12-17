module

public import Erdos1160.PrimeTimesSmaller

/-!
# Lifting the Sylow eleven subgroup at order 528

The preimage of a normal subgroup of order eleven has order twenty-two
or forty-four. Its unique Sylow eleven subgroup is characteristic.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- A quotient with a normal subgroup of order eleven lifts that subgroup
across a kernel of order two or four at order 528. -/
theorem has_normal_eleven_of_order528_quotient {G H : FiniteGrp.{0}}
    (f : G →* H) (hf : Function.Surjective f) (hG : Nat.card G = 528)
    (hK : Nat.card f.ker = 2 ∨ Nat.card f.ker = 4) (hH : HasNormalPrime 11 H) :
    HasNormalPrime 11 G := by
  obtain ⟨N, hNnormal, hN⟩ := hH
  let L := N.comap f
  let : L.Normal := hNnormal.comap f
  have hquot := Subgroup.card_ker_mul_card_of_surjective hf
  have hNindex := N.card_mul_index
  have hLindex := L.card_mul_index
  rw [hG] at hquot
  rw [hN] at hNindex
  rw [show L.index = N.index from N.index_comap_of_surjective hf, hG] at hLindex
  have hL : Nat.card L = 11 * Nat.card f.ker := by
    rcases hK with h | h
    · rw [h] at hquot ⊢
      have hi : N.index = 24 := by omega
      rw [hi] at hLindex
      omega
    · rw [h] at hquot ⊢
      have hi : N.index = 12 := by omega
      rw [hi] at hLindex
      omega
  have hpos : 0 < Nat.card f.ker := Nat.card_pos
  have hlt : Nat.card f.ker < 11 := by omega
  have hp : Nat.Prime 11 := by decide
  let : Fact (Nat.Prime 11) := ⟨hp⟩
  obtain ⟨P, hPnormal, hP⟩ := exists_normal_prime_of_card_mul_of_lt hp hpos hlt hL
  have hndvd : ¬ 11 ∣ Nat.card f.ker := fun h => (not_le_of_gt hlt) (Nat.le_of_dvd hpos h)
  let S : Sylow 11 L := Sylow.ofCard P (by
    rw [hP, hL, Nat.factorization_mul hp.ne_zero hpos.ne', Finsupp.add_apply,
      hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero, pow_one])
  let : P.Characteristic := S.characteristic_of_normal hPnormal
  exact ⟨P.map L.subtype, inferInstance,
    (Subgroup.card_map_of_injective L.subtype_injective).trans hP⟩

/--
info: 'Erdos1160.has_normal_eleven_of_order528_quotient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms has_normal_eleven_of_order528_quotient

end Erdos1160
