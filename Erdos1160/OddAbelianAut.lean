module

public import Erdos1160.AbelianSylowAut
public import Erdos1160.PrimeFrattini

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- A uniform two-part bound for odd-prime general linear groups gives the
corresponding automorphism bound for every finite nilpotent group of odd order. -/
theorem card_sylow_two_mulAut_odd_le_of_gl_bounds {H : Type*} [Group H] [Finite H]
    [Group.IsNilpotent H]
    (c : ℕ) (hgl : ∀ p d : ℕ, p.Prime → p ≠ 2 →
      ∀ T : Sylow 2 (Matrix.GeneralLinearGroup (Fin d) (ZMod p)), Nat.card T ≤ (p ^ d) ^ c)
    (hH : Odd (Nat.card H)) (S : Sylow 2 (MulAut H)) :
    Nat.card S ≤ Nat.card H ^ c := by
  apply card_sylow_two_mulAut_le_of_prime_components c _ S
  intro p P T
  have hp : (p : ℕ).Prime := Nat.prime_of_mem_primeFactors p.property
  have hp2 : (p : ℕ) ≠ 2 := fun h =>
    hH.not_two_dvd_nat (h ▸ Nat.dvd_of_mem_primeFactors p.property)
  let : Fact (Nat.Prime (p : ℕ)) := ⟨hp⟩
  obtain ⟨d, ⟨e⟩⟩ := frattini_prime_coordinates P.isPGroup'
  obtain ⟨R, f, hf⟩ := frattini_odd_sylow_two_gl_embedding hp2 P.isPGroup' T e
  have hd : (p : ℕ) ^ d ≤ Nat.card P :=
    Nat.le_of_dvd Nat.card_pos (prime_frattini_dimension_dvd_card e)
  calc
    _ ≤ Nat.card R := Nat.card_le_card_of_injective f hf
    _ ≤ ((p : ℕ) ^ d) ^ c := hgl p d hp hp2 R
    _ ≤ _ := Nat.pow_le_pow_left hd c

end Erdos1160

/-- info: 'Erdos1160.card_sylow_two_mulAut_odd_le_of_gl_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_two_mulAut_odd_le_of_gl_bounds
