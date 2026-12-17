module

public import Erdos1160.DihedralBinaryKernelCount
public import Erdos1160.SmallPrimeNormalTwo

@[expose] public section

namespace Erdos1160

/-- The order of a Sylow subgroup at an odd prime in the automorphism
group of a group of order two to the power a is at most four to the power a. -/
theorem card_sylow_odd_prime_mulAut_le_four_pow {P : Type*} [Group P] [Finite P]
    {p a : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hP : Nat.card P = 2 ^ a)
    (S : Sylow p (MulAut P)) : Nat.card S ≤ 4 ^ a := by
  have hp : p.Prime := Fact.out
  have hr := rank_le_of_card_two_pow P hP
  have hSylow := card_sylow_mulAut_dvd_gl_prime_part hp2 (IsPGroup.of_card hP) S
  calc
    _ ≤ p ^ (Higman.glCard (Group.rank P)).factorization p :=
      Nat.le_of_dvd (pow_pos hp.pos _) hSylow
    _ ≤ 4 ^ Group.rank P := Higman.odd_prime_part_glCard_le_four_pow hp hp2 _
    _ ≤ 4 ^ a := Nat.pow_le_pow_right (by decide) hr

end Erdos1160

/-- info: 'Erdos1160.card_sylow_odd_prime_mulAut_le_four_pow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sylow_odd_prime_mulAut_le_four_pow
