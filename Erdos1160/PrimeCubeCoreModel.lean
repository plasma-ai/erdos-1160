module

public import Erdos1160.SolvablePrimeCubeCore

import Erdos1160.External.Burnside.Burnside

@[expose] public section

namespace Erdos1160

local instance primeCubeCoreModelPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- An order with odd part (p^3) has only solvable group classes. -/
theorem isSolvable_of_card_two_pow_mul_prime_cube {G : Type*} [Group G] [Finite G]
    {p a : ℕ} [Fact p.Prime] (hG : Nat.card G = 2 ^ a * p ^ 3) : Group.IsSolvable G :=
  burnside_solvable hG

/-- Outside the normal Sylow two family, the Sylow two-core quotient has a
nontrivial binary complement and a self-centralizing odd Hall subgroup. -/
theorem prime_cube_core_model {G : Type*} [Group G] [Finite G]
    {p a : ℕ} [Fact p.Prime]
    (P : Sylow 2 G) (hp5 : 5 ≤ p) (hG : Nat.card G = 2 ^ a * p ^ 3)
    (hP : ¬ P.toSubgroup.Normal) :
    ∃ u, 1 ≤ u ∧ u ≤ a ∧ Nat.card P.normalCore = 2 ^ (a - u) ∧
      Nat.card (G ⧸ P.normalCore) = 2 ^ u * p ^ 3 ∧
      ∃ H : Subgroup (G ⧸ P.normalCore), H.Normal ∧ Nat.card H = p ^ 3 ∧
        Subgroup.centralizer (H : Set (G ⧸ P.normalCore)) ≤ H := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  let : Group.IsSolvable G := isSolvable_of_card_two_pow_mul_prime_cube hG
  have hodd : Odd (p ^ 3) := (hp.odd_of_ne_two hp2).pow
  let Q := G ⧸ P.normalCore
  obtain ⟨u, hua, hQ, S, _, _, _, hcentral⟩ :=
    exists_selfCentralizing_prime_core_of_solvable_sylow_two_core_quotient P hp2 hG
  obtain ⟨_, _, _, T, hT⟩ :=
    exists_normal_sylow_of_solvable_prime_cube_core_quotient P hp5 hG
  let : Unique (Sylow p Q) := Sylow.unique_of_normal T hT
  let : S.toSubgroup.Normal := (Subsingleton.elim T S : T = S) ▸ hT
  have hs : Subgroup.centralizer (S.toSubgroup : Set Q) ≤ S.toSubgroup := by
    rw [S.toSubgroup.normalCore_eq_self] at hcentral
    exact hcentral
  have hnd (v : ℕ) : ¬ p ∣ 2 ^ v := by
    intro h
    exact hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow h)).resolve_left hp.ne_one)
  have hS := (sylow_card_index_of_card_eq_prime_pow_mul S (hQ.trans (mul_comm _ _)) (hnd u)).1
  have hu : 1 ≤ u := by
    by_contra! hu
    have hzero : u = 0 := by omega
    have hi := P.normalCore.index_eq_card.trans hQ
    rw [hzero, pow_zero, one_mul] at hi
    have hindex := (sylow_card_index_of_card_eq_prime_pow_mul P hG hodd.not_two_dvd_nat).2
    have he := Subgroup.eq_of_index_dvd_index P.normalCore_le (by rw [hi, hindex])
    exact hP (he ▸ (inferInstance : P.normalCore.Normal))
  have hK : Nat.card P.normalCore = 2 ^ (a - u) := by
    have hprod := P.normalCore.card_mul_index
    rw [P.normalCore.index_eq_card, hQ, hG, ← mul_assoc] at hprod
    have hpow := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 3) hprod
    rw [← Nat.sub_add_cancel hua, pow_add] at hpow
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos u) hpow
  exact ⟨u, hu, hua, hK, hQ, S.toSubgroup, inferInstance, hS, hs⟩

end Erdos1160

/-- info: 'Erdos1160.prime_cube_core_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.prime_cube_core_model
