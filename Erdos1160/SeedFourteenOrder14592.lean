module

public import Erdos1160.CrossSylowAction
import all Erdos1160.SeedThirteenPrimeDegreeRows
import all Erdos1160.SeedFourteenAdditionalIncidenceRows
import all Erdos1160.Order3444Solvable
import Erdos1160.Order7296Solvable

public section

open Equiv Finset Subgroup
open Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem false_of_order14592_simple (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 14592) (hns : ¬ Group.IsSolvable G) : False := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  let P : Sylow 19 G := default
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 768) hG (by decide)
  have hr : Nat.card (Sylow 19 G) = 96 := forced_prime_sylow_count hns P hP hi (by decide +kernel)
  have hn := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, hr, hG] at hn
  have hN : Nat.card (normalizer (P : Set G)) = 152 := by omega
  let Q : Sylow 2 G := default
  obtain ⟨_, hiQ⟩ := sylow_card_index_of_card_eq_prime_pow_mul Q (a := 8) (k := 57) hG (by decide)
  obtain ⟨hd, hgt, _, hf⟩ := cross_sylow_count Q (by rw [hG]; decide) hns hiQ
  have ht : ∀ r ∈ (57 : ℕ).divisors, 1 < r → (3 < r ∨ 14592 ∣ r.factorial) →
      r = 19 ∨ r = 57 := by decide +kernel
  rcases ht _ hd hgt (Or.inr (hG ▸ hf)) with h | h
  · let : Fintype (Sylow 2 G) := Fintype.ofFinite _
    have hx := card_normalizer_dvd_of_prime_degree (by decide : Nat.Prime 19)
      (Nat.card_eq_fintype_card.symm.trans h) (MulAction.toPermHom G (Sylow 2 G))
      (injective_sylow_action_of_simple hgt) P.toSubgroup hP
    exact (by decide : ¬ 152 ∣ 19 * (19 - 1)) (hN ▸ hx)
  · have hfree (T : Sylow 2 G) : ¬ 19 ∣ Nat.card (normalizer (T : Set G)) := by
      have hh := (normalizer (T : Set G)).card_mul_index
      rw [← T.card_eq_index_normalizer, h, hG] at hh
      have he : Nat.card (normalizer (T : Set G)) = 256 := by omega
      rw [he]
      decide
    have hx := two_mul_normalizer_dvd_of_free_cross_sylow P hP (k := 3) (by decide)
      (by rw [hG]; decide) h hfree
    exact (by decide : ¬ 152 * 2 ∣ 19 ^ 3 * Nat.factorial 3 * (19 - 1)) (hN ▸ hx)

/-- Every group of order 14592 is solvable. -/
theorem nonsolvable_zero_14592 : gWith (fun G => ¬ Group.IsSolvable G) 14592 = 0 := by
  apply zero_of_additional_exclusions (by decide) {3648, 7296, 14592} (by decide +kernel)
  intro G _ hns hg
  simp only [mem_insert, mem_singleton] at hg
  rcases hg with h | h | h
  · exact hns (isSolvable_of_order3648 G h)
  · exact hns (isSolvable_of_order7296 G h)
  · exact false_of_order14592_simple G h hns

end Erdos1160.SeedFourteen
