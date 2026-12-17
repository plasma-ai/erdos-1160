module

public import Erdos1160.Order2100SimpleDivisors
public import Erdos1160.SingleSimpleSixtyRadicalFree
public import Erdos1160.NormalPrime

/-!
# The radical of a nonsolvable group of order 2100
-/

@[expose] public section

namespace Erdos1160

/-- The solvable radical has order 35 and the radical quotient has order 60. -/
theorem order2100_radical_orders (G : FiniteGrp.{0}) (hG : Nat.card G = 2100)
    (hns : ¬ Group.IsSolvable G) :
    Nat.card (solvableRadical G) = 35 ∧ Nat.card (G ⧸ solvableRadical G) = 60 := by
  let R := solvableRadical G
  let Q := FiniteGrp.of (G ⧸ R)
  have hbot : solvableRadical Q = ⊥ := by
    change solvableRadical (G ⧸ R) = ⊥
    exact quotient_solvableRadical_no_solvable_normal_subgroup G _ inferInstance inferInstance
  have hnon : 1 < Nat.card Q := by
    by_contra! h
    let : Subsingleton Q := Finite.card_le_one_iff_subsingleton.mp h
    let : Group.IsSolvable (G ⧸ R) := inferInstanceAs (Group.IsSolvable Q)
    exact hns (Group.isSolvable_of_subgroup_quotient R)
  have hd : Nat.card Q ∣ 2100 := hG ▸ R.card_quotient_dvd_card
  obtain ⟨hlo, hhi⟩ := sixty_dvd_and_card_dvd_720_of_simple_divisors Q hd (by decide) (by decide)
    (fun H hs hn hh => @order2100_simple_divisor_eq_sixty H hs hh hn) hbot hnon
  have h60 : Nat.card Q = 60 := Nat.dvd_antisymm (Nat.dvd_gcd hd hhi) hlo
  have hmul := R.card_mul_index
  rw [R.index_eq_card, hG] at hmul
  change Nat.card R * Nat.card Q = 2100 at hmul
  rw [h60] at hmul
  exact ⟨by change Nat.card R = 35; omega, h60⟩

/-- The unique Sylow seven subgroup of the order-35 radical is normal in the full group. -/
theorem order2100_has_normal_seven (G : FiniteGrp.{0}) (hG : Nat.card G = 2100)
    (hns : ¬ Group.IsSolvable G) : HasNormalPrime 7 G := by
  let R := solvableRadical G
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 R := default
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 5)
    (order2100_radical_orders G hG hns).1 (by decide)
  have hd : Nat.card (Sylow 7 R) ∣ 5 := hi ▸ P.card_dvd_index
  have hle := Nat.le_of_dvd (by decide : 0 < 5) hd
  have hm := card_sylow_modEq_one 7 R
  change Nat.card (Sylow 7 R) % 7 = 1 at hm
  let : Subsingleton (Sylow 7 R) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  let : P.toSubgroup.Characteristic := P.characteristic_of_normal P.normal_of_subsingleton
  exact ⟨P.toSubgroup.map R.subtype, inferInstance, (Subgroup.card_map_of_injective R.subtype_injective).trans hP⟩

end Erdos1160
