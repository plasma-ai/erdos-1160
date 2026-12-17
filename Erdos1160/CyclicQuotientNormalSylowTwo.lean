module

public import Erdos1160.NormalSylowTwoNilpotentComplementCount
public import Erdos1160.SylowCore

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Erdos1160

/-- A cyclic quotient by a normal 2-subgroup gives a normal Sylow 2-subgroup. -/
theorem exists_normal_sylow_two_of_cyclic_quotient {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hK : IsPGroup 2 K) (hcyc : IsCyclic (G ⧸ K)) :
    ∃ P : Sylow 2 G, (P : Subgroup G).Normal := by
  let : IsCyclic (G ⧸ K) := hcyc
  let Q : Sylow 2 (G ⧸ K) := Classical.choice inferInstance
  let π := QuotientGroup.mk' K
  have hπ : IsPGroup 2 π.ker := (QuotientGroup.ker_mk' K).symm ▸ hK
  have hsurj : (Q : Subgroup (G ⧸ K)) ≤ π.range := by simp [π]
  let P := Q.comapOfKerIsPGroup π hπ hsurj
  exact ⟨P, Subgroup.normal_comap π⟩

/-- At prime-power odd part, a cyclic quotient by a normal 2-subgroup puts the
ambient group in the normal Sylow 2 family with a nilpotent odd complement. -/
theorem hasNormalSylowTwoWithNilpotentComplement_of_cyclic_quotient
    {G : FiniteGrp.{0}} {a e p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hG : Nat.card G = 2 ^ a * p ^ e) (K : Subgroup G) [K.Normal]
    (hK : IsPGroup 2 K) (hcyc : IsCyclic (G ⧸ K)) :
    HasNormalSylowTwoWithNilpotentComplement (p ^ e) G := by
  let P : Sylow p G := Classical.choice inferInstance
  have hp : p.Prime := Fact.out
  have hnd : ¬ p ∣ 2 ^ a := fun h =>
    hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one)
  have hP := (sylow_card_index_of_card_eq_prime_pow_mul P (hG.trans (mul_comm _ _)) hnd).1
  exact ⟨exists_normal_sylow_two_of_cyclic_quotient K hK hcyc, P.toSubgroup, hP,
    P.isPGroup'.isNilpotent⟩

/-- info: 'Erdos1160.hasNormalSylowTwoWithNilpotentComplement_of_cyclic_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasNormalSylowTwoWithNilpotentComplement_of_cyclic_quotient

end Erdos1160
