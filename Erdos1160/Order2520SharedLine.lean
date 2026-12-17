module

public import Erdos1160.TISylowOrbit
public import Erdos1160.SylowCore
import Mathlib.GroupTheory.PGroup

/-!
# Shared lines in the seventy Sylow three subgroups
-/

@[expose] public section

open Subgroup

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 3)]

/-- Seventy Sylow subgroups of order nine cannot intersect pairwise trivially. -/
theorem order2520_exists_shared_line (hG : Nat.card G = 2520) (h3 : Nat.card (Sylow 3 G) = 70) :
    ∃ (P Q : Sylow 3 G) (L : Subgroup G), P ≠ Q ∧ Nat.card L = 3 ∧ L ≤ P.toSubgroup ∧ L ≤ Q.toSubgroup := by
  classical
  have hP (P : Sylow 3 G) : Nat.card P = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 280) hG (by decide)).1
  by_contra! hno
  have hti {P Q : Sylow 3 G} {x : G} (hx : x ≠ 1) (hxP : x ∈ P.toSubgroup)
      (hxQ : x ∈ Q.toSubgroup) : P = Q := by
    by_contra hn
    let L := P.toSubgroup ⊓ Q.toSubgroup
    have hxL : x ∈ L := ⟨hxP, hxQ⟩
    have hd : Nat.card L ∣ 9 := (hP P) ▸ card_dvd_of_le (show L ≤ P.toSubgroup from inf_le_left)
    have hc : ∀ n ∈ (9 : ℕ).divisors, n = 1 ∨ n = 3 ∨ n = 9 := by decide +kernel
    rcases hc _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) with h | h | h
    · have he := L.eq_bot_of_card_eq h
      exact hx (mem_bot.mp (he ▸ hxL))
    · exact hno P Q L hn h inf_le_left inf_le_right
    · have heP : L = P.toSubgroup := eq_of_le_of_card_ge inf_le_left ((hP P).trans h.symm).le
      have heQ : L = Q.toSubgroup := eq_of_le_of_card_ge inf_le_right ((hP Q).trans h.symm).le
      exact hn (Sylow.ext (heP.symm.trans heQ))
  let P : Sylow 3 G := default
  have hm := card_sylow_modEq_one_of_trivial_intersections P (fun hx hp hq => hti hx hp hq)
  rw [h3, hP] at hm
  exact (by decide : ¬ 70 ≡ 1 [MOD 9]) hm

/-- The absence of 5 and 7 in the line normalizer leaves orders 36 and 72.
In either case exactly four Sylow threes in this normalizer contain the line. -/
theorem order2520_shared_line_normalizer (hG : Nat.card G = 2520) {P Q : Sylow 3 G}
    (hPQ : P ≠ Q) (L : Subgroup G) (hLP : L ≤ P.toSubgroup) (hLQ : L ≤ Q.toSubgroup)
    (h5 : ¬ 5 ∣ Nat.card (normalizer (L : Set G))) (h7 : ¬ 7 ∣ Nat.card (normalizer (L : Set G))) :
    (Nat.card (normalizer (L : Set G)) = 36 ∨ Nat.card (normalizer (L : Set G)) = 72) ∧
    Nat.card (Sylow 3 (normalizer (L : Set G))) = 4 := by
  let N := normalizer (L : Set G)
  have hc (T : Sylow 3 G) : Nat.card T = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul T (a := 2) (k := 280) hG (by decide)).1
  have hle (T : Sylow 3 G) (h : L ≤ T.toSubgroup) : T.toSubgroup ≤ N := by
    let : IsMulCommutative T := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) (hc T)
    exact (le_centralizer_iff.mp (h.trans T.le_centralizer)).trans (centralizer_le_normalizer _)
  let R := P.subtype (hle P hLP)
  let S := Q.subtype (hle Q hLQ)
  have hR : Nat.card R = 9 := (Nat.card_congr (subgroupOfEquivOfLe (hle P hLP)).toEquiv).trans (hc P)
  have h4 : 1 < Nat.card (Sylow 3 N) := Finite.one_lt_card_iff_nontrivial.mpr
    ⟨⟨R, S, fun h => hPQ (Sylow.subtype_injective h)⟩⟩
  have hprod := R.card_mul_index
  rw [hR] at hprod
  have hd : Nat.card N ∣ 2520 := hG ▸ N.card_subgroup_dvd_card
  have hd9 : 9 ∣ Nat.card N := ⟨_, hprod.symm⟩
  have hcases : ∀ n ∈ (2520 : ℕ).divisors, 9 ∣ n → ¬ 5 ∣ n → ¬ 7 ∣ n →
      n = 9 ∨ n = 18 ∨ n = 36 ∨ n = 72 := by decide +kernel
  have h8 : R.index ∣ 8 := by
    rcases hcases _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hd9 h5 h7 with h | h | h | h
    · rw [show R.index = 1 by omega]; decide
    · rw [show R.index = 2 by omega]; decide
    · rw [show R.index = 4 by omega]; decide
    · rw [show R.index = 8 by omega]
  have hd8 := R.card_dvd_index.trans h8
  have hscases : ∀ n ∈ (8 : ℕ).divisors, 1 < n → n ≡ 1 [MOD 3] → n = 4 := by decide +kernel
  have hfour := hscases _ (Nat.mem_divisors.mpr ⟨hd8, by decide⟩) h4 (card_sylow_modEq_one 3 N)
  have hdiv := R.card_dvd_index
  rw [hfour] at hdiv
  obtain ⟨k, hk⟩ := hdiv
  have hpos := Nat.pos_of_ne_zero R.index_ne_zero_of_finite
  refine ⟨?_, hfour⟩
  change Nat.card N = 36 ∨ Nat.card N = 72
  rcases hcases _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hd9 h5 h7 with h | h | h | h <;> omega

end Erdos1160
