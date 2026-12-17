module

public import Erdos1160.TISylowOrbit
public import Erdos1160.Order4032SharedThirtySix
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.PGroup

/-!
# Shared lines in the 112 Sylow three subgroups
-/

@[expose] public section

open Subgroup

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 3)]

/-- The 112 Sylow subgroups of order nine cannot intersect pairwise trivially. -/
theorem order4032_exists_shared_line (hG : Nat.card G = 4032) (h3 : Nat.card (Sylow 3 G) = 112) :
    ∃ (P Q : Sylow 3 G) (L : Subgroup G), P ≠ Q ∧ Nat.card L = 3 ∧ L ≤ P.toSubgroup ∧ L ≤ Q.toSubgroup := by
  classical
  have hP (P : Sylow 3 G) : Nat.card P = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 448) hG (by decide)).1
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
  exact (by decide : ¬ 112 ≡ 1 [MOD 9]) hm

omit [Fact (Nat.Prime 3)] in
theorem order4032_seven_not_dvd_normalizer_of_three
    [Fact (Nat.Prime 7)] (hG : Nat.card G = 4032)
    (h7 : ∀ P : Sylow 7 G, Nat.card (Subgroup.normalizer (P : Set G)) = 14)
    (D : Subgroup G) (hD : Nat.card D = 3) :
    ¬ 7 ∣ Nat.card (Subgroup.normalizer (D : Set G)) := by
  classical
  let N := Subgroup.normalizer (D : Set G)
  intro hd
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := N) 7 hd
  let : IsCyclic D := isCyclic_of_prime_card hD
  let : Finite (MulAut D) := Finite.of_injective
    (fun e : MulAut D => (e : D → D)) DFunLike.coe_injective
  have hA : Nat.card (MulAut D) = 2 := by
    rw [IsCyclic.card_mulAut, hD]
    decide
  let f := D.normalizerMonoidHom
  have hy7 : orderOf (f y) ∣ 7 := (orderOf_map_dvd f y).trans (dvd_of_eq hy)
  have hy2 : orderOf (f y) ∣ 2 := (orderOf_dvd_natCard (f y)).trans (dvd_of_eq hA)
  have hyker : y ∈ f.ker := MonoidHom.mem_ker.mpr
    (orderOf_eq_one_iff.mp (Nat.dvd_one.mp (Nat.dvd_gcd hy7 hy2)))
  have hyC : (y : G) ∈ Subgroup.centralizer (D : Set G) := by
    change y ∈ D.normalizerMonoidHom.ker at hyker
    rwa [Subgroup.normalizerMonoidHom_ker] at hyker
  let Y := Subgroup.zpowers (y : G)
  have hY : Nat.card Y = 7 := by
    change Nat.card (Subgroup.zpowers (y : G)) = 7
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hy]
  let P : Sylow 7 G := Sylow.ofCard Y (by rw [hY, hG]; decide +kernel)
  have hNY : Nat.card (Subgroup.normalizer (Y : Set G)) = 14 := h7 P
  have hYD : Y ≤ Subgroup.centralizer (D : Set G) := Subgroup.zpowers_le.mpr hyC
  have hDY := (Subgroup.le_centralizer_iff.mp hYD).trans (Subgroup.centralizer_le_normalizer _)
  exact (by decide : ¬ 3 ∣ 14) (by
    rw [← hD, ← hNY]
    exact Subgroup.card_dvd_of_le hDY)

/-- A shared line whose normalizer has order below 144 has four local Sylow subgroups. -/
theorem order4032_shared_line_normalizer (hG : Nat.card G = 4032) {P Q : Sylow 3 G}
    (hPQ : P ≠ Q) (L : Subgroup G) (hLP : L ≤ P.toSubgroup) (hLQ : L ≤ Q.toSubgroup)
    (hsmall : Nat.card (normalizer (L : Set G)) < 144) (h7 : ¬ 7 ∣ Nat.card (normalizer (L : Set G))) :
    (Nat.card (normalizer (L : Set G)) = 36 ∨ Nat.card (normalizer (L : Set G)) = 72) ∧
    Nat.card (Sylow 3 (normalizer (L : Set G))) = 4 := by
  let N := normalizer (L : Set G)
  have hc (T : Sylow 3 G) : Nat.card T = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul T (a := 2) (k := 448) hG (by decide)).1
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
  have hd : Nat.card N ∣ 4032 := hG ▸ N.card_subgroup_dvd_card
  have hd9 : 9 ∣ Nat.card N := ⟨_, hprod.symm⟩
  have hcases : ∀ n ∈ (4032 : ℕ).divisors, 9 ∣ n → n < 144 → ¬ 7 ∣ n →
      n = 9 ∨ n = 18 ∨ n = 36 ∨ n = 72 := by decide +kernel
  have h8 : R.index ∣ 8 := by
    rcases hcases _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hd9 hsmall h7 with h | h | h | h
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
  rcases hcases _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hd9 hsmall h7 with h | h | h | h <;> omega

/-- Unless a small action already exists, every shared line has an order-72
normalizer containing four Sylow threes. -/
theorem order4032_shared_normalizer_of_no_small_index [Fact (Nat.Prime 7)] [IsSimpleGroup G]
    (hG : Nat.card G = 4032) (hindex : ¬ Order4032SmallIndex G)
    (h7 : ∀ P : Sylow 7 G, Nat.card (normalizer (P : Set G)) = 14)
    {P Q : Sylow 3 G} (hPQ : P ≠ Q) (L : Subgroup G) (hL : Nat.card L = 3)
    (hLP : L ≤ P.toSubgroup) (hLQ : L ≤ Q.toSubgroup) :
    Nat.card (normalizer (L : Set G)) = 72 ∧
      Nat.card (Sylow 3 (normalizer (L : Set G))) = 4 := by
  let N := normalizer (L : Set G)
  have hproper := order4032_normalizer_proper L (by rw [hL]; decide) (by rw [hL, hG]; decide)
  have hsmall : Nat.card N < 144 := lt_of_not_ge (fun h =>
    hindex (order4032_small_index_of_card hG N hproper h))
  obtain ⟨h, hfour⟩ := order4032_shared_line_normalizer hG hPQ L hLP hLQ hsmall
    (order4032_seven_not_dvd_normalizer_of_three hG h7 L hL)
  exact ⟨h.resolve_left (fun h36 =>
    hindex (order4032_small_index_of_shared_line_thirty_six hG hPQ L hL hLP hLQ h36)), hfour⟩

end Erdos1160
