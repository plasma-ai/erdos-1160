module

public import Erdos1160.OddAbelianAut
public import Erdos1160.OddGLTwoPart

@[expose] public section

namespace Erdos1160

/-- A Sylow two-subgroup of the automorphism group of an odd-order nilpotent
group has order at most the square of the group order. -/
theorem card_sylow_two_mulAut_odd_nilpotent_le {H : Type*} [Group H] [Finite H]
    [Group.IsNilpotent H]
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

end Erdos1160

/-- info: 'Erdos1160.card_sylow_two_mulAut_odd_nilpotent_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_mulAut_odd_nilpotent_le
