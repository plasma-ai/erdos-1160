module

public import Erdos1160.NormalPrime

import Erdos1160.AbelianOrderTwentySeven
import all Erdos1160.OrderFourHundredThirtyTwoInvariantThree
import all Erdos1160.OrderTwentySevenStructure
import all Erdos1160.OrderTwoHundredSixteenSylow

/-!
# Normal odd subgroups of groups of order 648

When there are four Sylow three subgroups, the conjugation action gives
a normal subgroup whose odd part is 81 or 27. The Sylow three subgroup
of this kernel is characteristic. A nonelementary kernel of order
27 then supplies a characteristic subgroup of order three.
-/

@[expose] public section

open Equiv

namespace Erdos1160

private theorem normal_eighty_one_or_twenty_seven_of_order_six_hundred_forty_eight
    (G : FiniteGrp.{0}) (hG : Nat.card G = 648) :
    (∃ N : Subgroup G, N.Normal ∧ Nat.card N = 81) ∨
      (∃ N : Subgroup G, N.Normal ∧ Nat.card N = 27) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := default
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 4) (k := 8) hG (by decide)
  have hd : Nat.card (Sylow 3 G) ∣ 8 := hi ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one 3 G
  have hb := Nat.le_of_dvd (by decide : 0 < 8) hd
  have hc : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 := by
    interval_cases h : Nat.card (Sylow 3 G)
    all_goals norm_num [h, Nat.ModEq] at *
  rcases hc with hc | hc
  · let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, hP⟩
  let u := MulAction.toPermHom G (Sylow 3 G)
  have hker_le : u.ker ≤ Subgroup.normalizer (P : Set G) := by
    intro x hx
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun v : Perm (Sylow 3 G) => v P) (MonoidHom.mem_ker.mp hx)
  have hNormCard : Nat.card (Subgroup.normalizer (P : Set G)) = 162 := by
    have h := (Subgroup.normalizer (P : Set G)).card_mul_index
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    omega
  have hKdvd : Nat.card u.ker ∣ 162 := hNormCard ▸ Subgroup.card_dvd_of_le hker_le
  have hS : Nat.card (Perm (Sylow 3 G)) = 24 := by
    rw [Nat.card_perm, hc]
    decide
  have hRd : Nat.card u.range ∣ 24 := hS ▸ u.range.card_subgroup_dvd_card
  have hprod := Subgroup.card_ker_mul_card_range u
  rw [hG] at hprod
  have hR4 : 4 ∣ Nat.card u.range := by
    obtain ⟨d, hd⟩ := hKdvd
    refine ⟨d, Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := u.ker)) ?_⟩
    rw [hprod, mul_left_comm, ← hd]
    decide
  have hR : Nat.card u.range = 4 ∨ Nat.card u.range = 8 ∨
      Nat.card u.range = 12 ∨ Nat.card u.range = 24 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 24) hRd
    interval_cases h : Nat.card u.range <;> norm_num [h] at *
  rcases hR with hR | hR | hR | hR
  · have hK : Nat.card u.ker = 3 ^ 4 * 2 := by rw [hR] at hprod; omega
    obtain ⟨K, hKN, hKc, _⟩ := normal_three_power_in_normal_subgroup u.ker hK (Or.inr rfl)
    exact Or.inl ⟨K, hKN, hKc⟩
  · have hK : Nat.card u.ker = 3 ^ 4 * 1 := by rw [hR] at hprod; omega
    obtain ⟨K, hKN, hKc, _⟩ := normal_three_power_in_normal_subgroup u.ker hK (Or.inl rfl)
    exact Or.inl ⟨K, hKN, hKc⟩
  · have hK : Nat.card u.ker = 3 ^ 3 * 2 := by rw [hR] at hprod; omega
    obtain ⟨K, hKN, hKc, _⟩ := normal_three_power_in_normal_subgroup u.ker hK (Or.inr rfl)
    exact Or.inr ⟨K, hKN, hKc⟩
  · have hK : Nat.card u.ker = 27 := by rw [hR] at hprod; omega
    exact Or.inr ⟨u.ker, inferInstance, hK⟩

/-- The odd normal subgroups sufficient to count the groups of order 648. -/
theorem order_six_hundred_forty_eight_normal_eighty_one_or_three_or_elementary_twenty_seven
    (G : FiniteGrp.{0}) (hG : Nat.card G = 648) :
    (∃ N : Subgroup G, N.Normal ∧ Nat.card N = 81) ∨ HasNormalThree G ∨
      (∃ N : Subgroup G, N.Normal ∧ Nonempty (N ≃* Multiplicative (Fin 3 → ZMod 3))) := by
  rcases normal_eighty_one_or_twenty_seven_of_order_six_hundred_forty_eight G hG with
    h | ⟨N, hn, hN⟩
  · exact Or.inl h
  let : N.Normal := hn
  refine Or.inr ?_
  by_cases hc : IsMulCommutative N
  · let : CommGroup N := { (inferInstance : Group N) with mul_comm := hc.is_comm.comm }
    rcases abelian_order_twenty_seven_models (FiniteGrp.of N) hN hc.is_comm.comm with
      hcyclic | hmixed | helem
    · left
      obtain ⟨e⟩ := hcyclic
      let e' : N ≃* Multiplicative (ZMod 27) := e
      let K := (powMonoidHom (α := N) 9).range
      let : K.Characteristic := power_range_characteristic 9
      apply has_normal_three_of_characteristic G N K
      change Nat.card (powMonoidHom (α := N) 9).range = 3
      refine (card_power_range_congr e' 9).trans ?_
      rw [card_cubes_range_eq_of_finset]
      decide +kernel
    · left
      obtain ⟨e⟩ := hmixed
      let e' : N ≃* Multiplicative (ZMod 9) × Multiplicative (ZMod 3) := e
      let K := (powMonoidHom (α := N) 3).range
      let : K.Characteristic := power_range_characteristic 3
      apply has_normal_three_of_characteristic G N K
      change Nat.card (powMonoidHom (α := N) 3).range = 3
      refine (card_power_range_congr e' 3).trans ?_
      rw [card_cubes_range_eq_of_finset]
      decide +kernel
    · obtain ⟨e⟩ := helem
      exact Or.inr ⟨N, hn, ⟨e.trans (MulEquiv.piMultiplicative (fun _ : Fin 3 => ZMod 3)).symm⟩⟩
  · let C := Subgroup.center N
    exact Or.inl ⟨C.map N.subtype, inferInstance,
      (Subgroup.card_map_of_injective N.subtype_injective).trans (center_card_of_noncommutative hN hc)⟩

end Erdos1160

/--
info: 'Erdos1160.order_six_hundred_forty_eight_normal_eighty_one_or_three_or_elementary_twenty_seven' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_six_hundred_forty_eight_normal_eighty_one_or_three_or_elementary_twenty_seven
