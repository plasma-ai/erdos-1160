module

public import Erdos1160.NormalAbelianHallCount
public import Erdos1160.OddAbelianAut
public import Erdos1160.OddGLTwoPart

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- A Sylow two-subgroup of the automorphism group of an odd-order abelian
group has order at most the square of the group order. -/
theorem card_sylow_two_mulAut_odd_abelian_le {H : Type*} [CommGroup H] [Finite H]
    (hH : Odd (Nat.card H)) (S : Sylow 2 (MulAut H)) :
    Nat.card S ≤ Nat.card H ^ 2 := by
  apply card_sylow_two_mulAut_odd_le_of_gl_bounds 2 _ hH S
  intro p d hp hp2 T
  let : Fact p.Prime := ⟨hp⟩
  have hodd : Odd (Fintype.card (ZMod p)) := by
    rw [ZMod.card]
    exact hp.odd_of_ne_two hp2
  have h := card_sylow_two_gl_field_le_card_pow hodd d T
  rwa [ZMod.card, mul_comm 2 d, pow_mul] at h

/-- The normal abelian odd Hall classes are bounded by the abelian Hall count,
the complement count, and an explicit action factor. -/
theorem normal_abelian_hall_classes_le {b : ℕ} (a : ℕ) (hb : Odd b) :
    gWith (HasNormalAbelian b) (b * 2 ^ a) ≤
      gWith IsAbelian b * (g (2 ^ a) * b ^ (2 * a)) := by
  rw [pow_mul]
  apply normal_abelian_hall_classes_le_of_sylow_order_bound a hb
  intro N hN hAb S
  let : CommGroup N := { (inferInstance : Group N) with mul_comm := hAb }
  have hodd : Odd (Nat.card N) := hN.symm ▸ hb
  have h := card_sylow_two_mulAut_odd_abelian_le hodd S
  rwa [hN] at h

end Erdos1160

/-- info: 'Erdos1160.normal_abelian_hall_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_abelian_hall_classes_le
