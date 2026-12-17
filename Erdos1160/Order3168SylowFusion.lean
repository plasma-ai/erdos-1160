module

public import Erdos1160.CyclicSylowInverseFusion
public import Erdos1160.SimpleSylowDivisorSolvability
import Erdos1160.Order264SharpFor792
import Erdos1160.Order792Sylow
import Erdos1160.SylowPrimeSuccessorKernel
import all Erdos1160.CumulativeTwelveSimpleDivisorSolvability
import Erdos1160.FiniteOddNonsolvableCounts
import all Erdos1160.Order1260SimpleDivisors

/-!
# The Sylow eleven subgroup at order 3168

The normal subgroup at order 264 and the Sylow eleven action exclude
nonsolvable simple groups at every proper divisor order. A nonsolvable group of order
3168 is therefore simple.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- Every group of proper divisor order of 3168 is solvable. -/
theorem isSolvable_of_proper_dvd_order3168 (G : FiniteGrp.{0})
    (hd : Nat.card G ∣ 3168) (hlt : Nat.card G < 3168) : Group.IsSolvable G := by
  refine isSolvable_of_simple_divisor_orders (n := Nat.card G) ?_ G rfl
  intro H hH hsimple
  let : IsSimpleGroup H := hsimple
  by_cases h264 : Nat.card H = 264
  · exact (false_of_proper_normal_size (order_two_hundred_sixty_four_has_normal_eleven H h264)
      (by decide) (by rw [h264]; decide)).elim
  have hcert : ∀ m ∈ (3168 : ℕ).divisors, m < 3168 → m ≠ 264 → m.primeFactors.card ≤ 2 ∨
      11 ∈ m.primeFactors ∧ m.factorization 11 = 1 ∧
        ∀ d ∈ (m / 11 ^ m.factorization 11).divisors, d ≡ 1 [MOD 11] →
          d = 1 ∨ (m / d).Coprime 10 ∨ (d = 12 ∧ ¬ m / d ∣ 110) := by decide +kernel
  rcases hcert _ (Nat.mem_divisors.mpr ⟨hH.trans hd, by decide⟩)
      ((Nat.le_of_dvd Nat.card_pos hH).trans_lt hlt) h264 with htwo | ⟨hp, he, hc⟩
  · exact isSolvable_of_primeFactors_card_le_two H htwo
  by_contra hn
  obtain ⟨d, hdm, hmod, hgt, _, hs⟩ := exists_simple_sylow_count hn rfl hp
  rcases hc d hdm hmod with h | h | ⟨h, hdiv⟩
  · omega
  · exact (hs he).1 h
  · exact hdiv ((hs he).2 h)

/-- A nonsolvable group of order 3168 has no proper nontrivial normal subgroup. -/
theorem isSimpleGroup_of_order3168_nonsolvable (G : FiniteGrp.{0}) (hG : Nat.card G = 3168)
    (hn : ¬ Group.IsSolvable G) : IsSimpleGroup G := by
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; decide)
  refine ⟨fun N hnormal => ?_⟩
  by_contra! he
  let : N.Normal := hnormal
  have hlt : Nat.card N < Nat.card G := by
    rw [← N.card_mul_index]
    exact (lt_mul_iff_one_lt_right Nat.card_pos).mpr (one_lt_index_of_ne_top he.2)
  have hq : Nat.card (G ⧸ N) < Nat.card G := by
    rw [card_eq_card_quotient_mul_card_subgroup N]
    exact (lt_mul_iff_one_lt_right Nat.card_pos).mpr (N.one_lt_card_iff_ne_bot.mpr he.1)
  have hdq : Nat.card (G ⧸ N) ∣ Nat.card G := ⟨Nat.card N, card_eq_card_quotient_mul_card_subgroup N⟩
  let : Group.IsSolvable N := isSolvable_of_proper_dvd_order3168 (FiniteGrp.of N)
    (hG ▸ N.card_subgroup_dvd_card) (hG ▸ hlt)
  let : Group.IsSolvable (G ⧸ N) := isSolvable_of_proper_dvd_order3168 (FiniteGrp.of (G ⧸ N))
    (hG ▸ hdq) (hG ▸ hq)
  exact hn (Group.isSolvable_of_subgroup_quotient N)

/-- In the faithful action on the twelve Sylow eleven subgroups, the point
stabilizer would have order 264 dividing 110. -/
private theorem false_of_order3168_twelve_sylows (G : FiniteGrp.{0}) [IsSimpleGroup G]
    [Fact (Nat.Prime 11)] (hG : Nat.card G = 3168) (P : Sylow 11 G)
    (hP : ∀ Q : Sylow 11 G, Nat.card Q = 11) (hc : Nat.card (Sylow 11 G) = 12) : False := by
  classical
  let : Fintype (Sylow 11 G) := Fintype.ofFinite _
  have hX : Fintype.card (Sylow 11 G) = 11 + 1 := Nat.card_eq_fintype_card.symm.trans hc
  let K := (MulAction.toPermHom G (Sylow 11 G)).ker
  have hk := sylow_prime_action_kernel_divisors P hP hc (by decide)
    (a := 264) (b := 110) (by rw [hG]) (fun s hs _ =>
      card_normalizer_prime_perm_succ_dvd (by decide : Nat.Prime 11) hX (zpowers s)
        ((Nat.card_zpowers s).trans hs))
  change Nat.card K ∈ (264 : ℕ).divisors ∧ ¬ 11 ∣ Nat.card K ∧ 264 / Nat.card K ∣ 110 at hk
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with hb | ht
  · have h := hk.2.2
    rw [hb, card_bot, Nat.div_one] at h
    exact (by decide : ¬ 264 ∣ 110) h
  · have h := hk.2.1
    rw [ht, card_top, hG] at h
    exact h (by decide)

/-- A Sylow eleven normalizer in a nonsolvable group of order 3168 has order 22. -/
theorem order3168_sylow_eleven (G : FiniteGrp.{0}) (hG : Nat.card G = 3168)
    (hn : ¬ Group.IsSolvable G) [Fact (Nat.Prime 11)] (P : Sylow 11 G) :
    Nat.card P = 11 ∧ Nat.card (Sylow 11 G) = 144 ∧ Nat.card (normalizer (P : Set G)) = 22 := by
  let : IsSimpleGroup G := isSimpleGroup_of_order3168_nonsolvable G hG hn
  have hP (Q : Sylow 11 G) : Nat.card Q = 11 ∧ Q.index = 288 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 288) hG (by decide)
  have hdiv : Nat.card (Sylow 11 G) ∣ 288 := (hP P).2 ▸ P.card_dvd_index
  have hcases : ∀ k ∈ (288 : ℕ).divisors, k ≡ 1 [MOD 11] → k = 1 ∨ k = 12 ∨ k = 144 := by decide +kernel
  have h := (hcases _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩)
    (card_sylow_modEq_one 11 G)).resolve_left (false_of_unique_prime_sylow hn P (hP P).1)
  have hc := h.resolve_left (false_of_order3168_twelve_sylows G hG P (fun Q => (hP Q).1))
  have hh := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, hc, hG] at hh
  exact ⟨(hP P).1, hc, by omega⟩

namespace Order3168

/-- A nonsolvable group of order 3168 supplies the order, centralizer and
fusion data for restriction to a cyclic subgroup of order eleven. -/
theorem exists_generator_with_fusion (G : FiniteGrp.{0}) (hG : Nat.card G = 3168)
    (hn : ¬ Group.IsSolvable G) :
    ∃ x : G, orderOf x = 11 ∧
      (∀ a : ZMod 11, a ≠ 0 → Nat.card (centralizer ({x ^ a.val} : Set G)) = 11) ∧
      (∀ a b : ZMod 11, a ≠ 0 → b ≠ 0 →
        (IsConj (x ^ a.val) (x ^ b.val) ↔ b = a ∨ b = -a)) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : IsSimpleGroup G := isSimpleGroup_of_order3168_nonsolvable G hG hn
  let P : Sylow 11 G := default
  obtain ⟨hP, _, hN⟩ := order3168_sylow_eleven G hG hn P
  exact exists_generator_with_inverse_sylow_fusion hn P hP hN

end Order3168

end Erdos1160
