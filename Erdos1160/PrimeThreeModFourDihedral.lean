module

public import Erdos1160.CyclicQuotientNormalSylowTwo
public import Erdos1160.GroupExtensionKernelCount
public import Erdos1160.PrimeThreeModFourTransfer
public import Erdos1160.TwicePrimeModels

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- With prime odd part congruent to three modulo four, a group whose Sylow
two-subgroups are nonnormal is an extension with dihedral quotient. -/
theorem extensionOfKernelOrder_dihedral_of_prime_three_mod_four_of_nonnormal_two
    {p a : ℕ} [Fact p.Prime] (G : FiniteGrp.{0})
    (hG : Nat.card G = 2 ^ a * p) (hp4 : p % 4 = 3)
    (hTwo : ¬ HasNormalSylowTwo G) :
    ExtensionOfKernelOrder (2 ^ (a - 1)) (DihedralGroup p) G := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  obtain ⟨K, hK, hk, hq⟩ :=
    exists_normal_two_subgroup_quotient_twice_prime_of_three_mod_four hG hp4 hTwo
  let : K.Normal := hK
  rcases order_twice_prime_models hp hp2 (G ⧸ K) hq with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have hcyc : IsCyclic (G ⧸ K) := isCyclic_of_surjective e.symm e.symm.surjective
    exact False.elim (hTwo (exists_normal_sylow_two_of_cyclic_quotient K
      (IsPGroup.of_card hk) hcyc))
  · rw [← hk]
    exact extensionOfKernelOrder_of_quotient (E := G) K e

end Erdos1160

/-- info: 'Erdos1160.extensionOfKernelOrder_dihedral_of_prime_three_mod_four_of_nonnormal_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.extensionOfKernelOrder_dihedral_of_prime_three_mod_four_of_nonnormal_two
