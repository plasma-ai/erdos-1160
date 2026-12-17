module

public import Erdos1160.Order2880SylowFiveParity
import all Erdos1160.Order2520SylowFusion
import all Erdos1160.Order1260SimpleDivisors
import Erdos1160.External.Burnside.Burnside

/-! # Excluding simple groups of orders 1440 and 2880 -/

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem order2880_three_not_dvd_normalizer_five {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] [Fact (Nat.Prime 5)] (hG : Nat.card G = 2880)
    (hns : ¬ Group.IsSolvable G) (P : Sylow 5 G) (hP : Nat.card P = 5) :
    ¬ 3 ∣ Nat.card (normalizer (P : Set G)) := by
  classical
  let : Fintype G := Fintype.ofFinite _
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  intro hd
  obtain ⟨D, hD, hDC⟩ := prime_sylow_commuting_subgroup_of_dvd_normalizer P hP
    (q := 3) hd (by decide)
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := D) 3 (hD.symm ▸ dvd_rfl)
  let z : G := a
  have hz : orderOf z = 3 := (Subgroup.orderOf_coe a).trans ha
  let C := centralizer ({z} : Set G)
  have hPC : P.toSubgroup ≤ C := fun x hx => mem_centralizer_singleton_iff.mpr (hDC a.property x hx)
  have h3 : IsPGroup 3 D := IsPGroup.of_card (n := 1) hD
  obtain ⟨Q, hQ⟩ := h3.exists_le_sylow
  have h9 : Nat.card Q = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 320) hG (by decide)).1
  let : IsMulCommutative Q := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) h9
  have hQC : Q.toSubgroup ≤ C := fun x hx => mem_centralizer_singleton_iff.mpr
    (congrArg Subtype.val ((inferInstance : IsMulCommutative Q).is_comm.comm ⟨x,hx⟩ ⟨z,hQ a.property⟩))
  have h45 : 45 ∣ Nat.card C := Nat.lcm_dvd (hP ▸ card_dvd_of_le hPC) (h9 ▸ card_dvd_of_le hQC)
  let b := Nat.card (ConjClasses.mk z).carrier
  have he : b * Nat.card C = 2880 := (ConjClasses.nat_card_carrier_mul_card_centralizer z).trans hG
  obtain ⟨m, hm⟩ := h45
  have h64 : b ∣ 2 ^ 6 := by
    refine ⟨m, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 45)
    calc
      45 * 2 ^ 6 = 2880 := by decide
      _ = b * (45 * m) := by rw [← hm, he]
      _ = 45 * (b * m) := by ac_rfl
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp h64
  have hab : ¬ IsMulCommutative G := fun h => by
    let : IsMulCommutative G := h
    exact hns inferInstance
  exact not_isSimpleGroup_of_conjClasses_card_eq_prime_pow hab Nat.prime_two
    (show z ≠ 1 by intro h; simp [h] at hz) hk

theorem order2880_not_simple {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 2880) (hns : ¬ Group.IsSolvable G) : False := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  have hP (Q : Sylow 5 G) : Nat.card Q = 5 ∧ Q.index = 576 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 576) hG (by decide)
  let N := normalizer (P : Set G)
  have hprod : Nat.card N * Nat.card (Sylow 5 G) = 2880 := by
    rw [P.card_eq_index_normalizer]
    exact N.card_mul_index.trans hG
  have hN : Nat.card N = 2880 / Nat.card (Sylow 5 G) := by
    rw [← hprod, Nat.mul_div_cancel _ Nat.card_pos]
  have h3 := order2880_three_not_dvd_normalizer_five hG hns P (hP P).1
  have hd : Nat.card (Sylow 5 G) ∣ 576 := (hP P).2 ▸ P.card_dvd_index
  have test : ∀ d ∈ (576 : ℕ).divisors, d ≡ 1 [MOD 5] → ¬ 3 ∣ 2880/d →
      d = 36 ∨ d = 576 := by decide +kernel
  rcases test _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 5 G) (hN ▸ h3) with h | h
  · exact false_of_simple_thirty_six_sylow_fives_of_normalizer (by rw [hG]; decide)
      (fun Q => (hP Q).1) h P (Or.inr (by rw [hN, h]))
  · exact false_of_coprime_prime_sylow_normalizer hns P (hP P).1 (by rw [hN, h]; decide)

theorem order1440_not_simple_of_radical_free {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 1440)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) : False := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  exact false_of_simple_thirty_six_sylow_fives_of_normalizer (by rw [hG]; decide)
    (fun Q => (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 288) hG (by decide)).1)
    (order1440_radical_free_card_sylow_five hG hrad) P
    (Or.inl (order1440_radical_free_card_normalizer_five hG hrad P))

end Erdos1160
