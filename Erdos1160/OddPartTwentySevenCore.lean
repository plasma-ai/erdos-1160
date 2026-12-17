module

public import Erdos1160.PrimeCubeCoreModel
public import Erdos1160.SolvableOddCoreQuotient

@[expose] public section

namespace Erdos1160

local instance oddPartTwentySevenCorePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance oddPartTwentySevenCorePrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- The binary core and its quotient fix the two exponents contributing
to a count at odd part twenty-seven. -/
theorem odd_part_twenty_seven_core_data {G : Type*} [Group G] [Finite G]
    {a : ℕ} (P : Sylow 2 G) (hG : Nat.card G = 2 ^ a * 27) (hP : ¬ P.toSubgroup.Normal) :
    ∃ u, 1 ≤ u ∧ u ≤ a ∧ Nat.card P.normalCore = 2 ^ (a - u) ∧
      Nat.card (G ⧸ P.normalCore) = 2 ^ u * 27 := by
  obtain ⟨u, hua, hQ, _⟩ := exists_card_sylow_core_quotient P hG (by decide : ¬ 2 ∣ 27)
  have hu : 1 ≤ u := by
    by_contra! hu
    have hzero : u = 0 := by omega
    have hi := P.normalCore.index_eq_card.trans hQ
    rw [hzero, pow_zero, one_mul] at hi
    have hindex := (sylow_card_index_of_card_eq_prime_pow_mul P hG (by decide : ¬ 2 ∣ 27)).2
    have he := Subgroup.eq_of_index_dvd_index P.normalCore_le (by rw [hi, hindex])
    exact hP (he ▸ (inferInstance : P.normalCore.Normal))
  have hK : Nat.card P.normalCore = 2 ^ (a - u) := by
    have hprod := P.normalCore.card_mul_index
    rw [P.normalCore.index_eq_card, hQ, hG, ← mul_assoc] at hprod
    have hpow := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 27) hprod
    rw [← Nat.sub_add_cancel hua, pow_add] at hpow
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos u) hpow
  exact ⟨u, hu, hua, hK, hQ⟩

/-- A normal Sylow three subgroup of the binary core quotient is
self-centralizing. -/
theorem odd_part_twenty_seven_core_normal_sylow_selfCentralizing {G : Type*} [Group G] [Finite G]
    {a u : ℕ} (P : Sylow 2 G) (hG : Nat.card G = 2 ^ a * 27)
    (hQ : Nat.card (G ⧸ P.normalCore) = 2 ^ u * 27)
    (S : Sylow 3 (G ⧸ P.normalCore)) (hS : S.toSubgroup.Normal) :
    Nat.card S = 27 ∧ Subgroup.centralizer (S.toSubgroup : Set (G ⧸ P.normalCore)) ≤ S.toSubgroup := by
  let : Group.IsSolvable G := isSolvable_of_card_two_pow_mul_prime_cube (p := 3) hG
  obtain ⟨_, _, _, T, _, _, _, hcentral⟩ :=
    exists_selfCentralizing_prime_core_of_solvable_sylow_two_core_quotient P (by decide : 3 ≠ 2)
      (e := 3) hG
  let : Unique (Sylow 3 (G ⧸ P.normalCore)) := Sylow.unique_of_normal S hS
  have he : T = S := Subsingleton.elim _ _
  let : S.toSubgroup.Normal := hS
  rw [he, S.toSubgroup.normalCore_eq_self] at hcentral
  have hnd : ¬ 3 ∣ 2 ^ u := by
    intro h
    have h' := Nat.prime_three.dvd_of_dvd_pow h
    omega
  exact ⟨(sylow_card_index_of_card_eq_prime_pow_mul S (a := 3) (hQ.trans (mul_comm _ _)) hnd).1, hcentral⟩

end Erdos1160

/-- info: 'Erdos1160.odd_part_twenty_seven_core_normal_sylow_selfCentralizing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.odd_part_twenty_seven_core_normal_sylow_selfCentralizing
