module

public import Erdos1160.Order4032SharedSymmetricQuotient
public import Mathlib.Algebra.Category.Grp.FiniteGrp
public import Mathlib.GroupTheory.Solvable
import Erdos1160.Order4032ThreeSevenGeneration

/-! # A permutation action of degree at most 28 at simple order 4032 -/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- Every simple nonsolvable group of order 4032 has a proper subgroup of index at most 28. -/
theorem order4032_simple_small_index (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 4032) (hns : ¬ Group.IsSolvable G) : Order4032SmallIndex G := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 3 G := default
  let B := normalizer (P : Set G)
  obtain ⟨hP, hPi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 448) hG (by decide)
  have hp : B ≠ ⊤ := order4032_normalizer_proper P.toSubgroup (by rw [hP]; decide) (by rw [hP, hG]; decide)
  have hb := B.card_mul_index
  have hi : B.index = Nat.card (Sylow 3 G) := P.card_eq_index_normalizer.symm
  rw [hi, hG] at hb
  have test : ∀ n ∈ (448 : ℕ).divisors, n ≡ 1 [MOD 3] →
      n ≤ 28 ∨ n = 64 ∨ n = 112 ∨ n = 448 := by decide +kernel
  rcases test _ (Nat.mem_divisors.mpr ⟨hPi ▸ P.card_dvd_index, by decide⟩)
      (card_sylow_modEq_one 3 G) with h | h | h | h
  · exact ⟨B, hp, hi.trans_le h⟩
  · have hB : Nat.card B = 63 := by rw [h] at hb; omega
    obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := B) 7 (hB ▸ (by decide : 7 ∣ 63))
    obtain ⟨b, hb'⟩ := exists_prime_orderOf_dvd_card' (G := B) 3 (hB ▸ (by decide : 3 ∣ 63))
    let X := zpowers (a : G)
    have hX : Nat.card X = 7 := (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe a).trans ha)
    let T : Sylow 7 G := Sylow.ofCard X (by rw [hX, hG]; decide +kernel)
    have he := order4032_three_seven_generate G hG hns T (b : G) ((Subgroup.orderOf_coe b).trans hb')
    exact (hp (top_le_iff.mp (he ▸ sup_le (zpowers_le.mpr a.property) (zpowers_le.mpr b.property)))).elim
  · apply order4032_small_index_of_shared_three hG h
    intro T
    have hh := (normalizer (T : Set G)).card_mul_index
    rw [← T.card_eq_index_normalizer, order4032_simple_sylow_seven G hG hns, hG] at hh
    omega
  · have hB : Nat.card B = 9 := by rw [h] at hb; omega
    have hPB : P.toSubgroup = B := eq_of_le_of_card_ge P.le_normalizer (hB.trans hP.symm).le
    let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hP
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := P.toSubgroup) 3 (hP ▸ (by decide : 3 ∣ 9))
    have he := order4032_eq_one_of_normalizer_fixed hG P x (fun n hn =>
      (P.le_centralizer x.property) n (hPB.symm ▸ hn))
    rw [he, orderOf_one] at hx
    contradiction

end Erdos1160
