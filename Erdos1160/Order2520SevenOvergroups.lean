module

public import Erdos1160.OrderThreeHundredFifteen
public import Erdos1160.OrderTwentyOneTableModel
import Erdos1160.SylowCore

/-!
# Overgroups of a Sylow seven normalizer of index 120
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- All noncommutative groups of order 21 use the same marked table. -/
theorem exists_orderTwentyOne_table_two (H : Type*) [Group H] [Finite H] (hH : Nat.card H = 21)
    (hn : ∃ x y : H, x * y ≠ y * x) :
    ∃ e : Fin 21 ≃ H, e 0 = 1 ∧ ∀ x y, e (orderTwentyOneMul 2 x y) = e x * e y := by
  obtain ⟨c, hc, e, h0, hm⟩ := exists_orderTwentyOne_table_equiv H hH
  rcases hc with rfl | rfl
  · have hcomm : ∀ x y : Fin 21, orderTwentyOneMul 1 x y = orderTwentyOneMul 1 y x := by decide +kernel
    obtain ⟨u, v, huv⟩ := hn
    obtain ⟨x, rfl⟩ := e.surjective u
    obtain ⟨y, rfl⟩ := e.surjective v
    exact (huv ((hm x y).symm.trans ((congrArg e (hcomm x y)).trans (hm y x)))).elim
  · exact ⟨e, h0, hm⟩

/-- A proper subgroup strictly containing this normalizer has order 168 and index 15.
The other Sylow-arithmetic possibility, order 315, has a unique Sylow seven subgroup. -/
theorem order2520_strict_seven_overgroup {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 7)]
    (hG : Nat.card G = 2520) (P : Sylow 7 G) (hs : Nat.card (Sylow 7 G) = 120)
    (M : Subgroup G) (hlt : normalizer (P : Set G) < M) (hM : M ≠ ⊤) :
    Nat.card M = 168 ∧ M.index = 15 := by
  let N := normalizer (P : Set G)
  have hNM : N ≤ M := hlt.le
  have hPM : P.toSubgroup ≤ M := P.le_normalizer.trans hNM
  let R := P.subtype hPM
  have hNidx : N.index = 120 := P.card_eq_index_normalizer.symm.trans hs
  have hN : Nat.card N = 21 := by
    have h := N.card_mul_index
    rw [hNidx, hG] at h
    omega
  have hRN : normalizer (R : Set M) = N.subgroupOf M := (subgroupOf_normalizer_eq hPM).symm
  have hNc : Nat.card (normalizer (R : Set M)) = 21 := by
    rw [hRN, Nat.card_congr (subgroupOfEquivOfLe hNM).toEquiv, hN]
  have hprod := (normalizer (R : Set M)).card_mul_index
  rw [hNc, ← R.card_eq_index_normalizer] at hprod
  have hMprod := M.card_mul_index
  rw [hG, ← hprod, Nat.mul_assoc] at hMprod
  have hdi : Nat.card (Sylow 7 M) * M.index = 120 := by omega
  have hdiv : Nat.card (Sylow 7 M) ∣ 120 := ⟨_, hdi.symm⟩
  have hgt : 1 < Nat.card (Sylow 7 M) := by
    have hh := card_lt_of_lt hlt
    change Nat.card N < Nat.card M at hh
    rw [hN, ← hprod] at hh
    omega
  have hidx := one_lt_index_of_ne_top hM
  have hcases : ∀ n ∈ (120 : ℕ).divisors, 1 < n → n ≡ 1 [MOD 7] → n = 8 ∨ n = 15 ∨ n = 120 := by
    decide +kernel
  rcases hcases _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) hgt (card_sylow_modEq_one 7 M) with h | h | h
  · rw [h] at hprod hdi
    exact ⟨by omega, by omega⟩
  · have h315 : Nat.card M = 315 := by rw [← hprod, h]
    obtain ⟨D, hDn, hD⟩ := exists_normal_seven_of_card_three_hundred_fifteen h315
    let Q : Sylow 7 M := Sylow.ofCard D (by rw [h315, hD]; decide +kernel)
    let _ := Sylow.unique_of_normal Q hDn
    have he := Finite.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (Sylow 7 M))
    omega
  · rw [h] at hdi
    omega

end Erdos1160
