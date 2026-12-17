module

public import Erdos1160.SimpleSylowDivisorSolvability
import all Erdos1160.Order1260SimpleDivisors
import Erdos1160.OrderSevenHundredFiftySix
import Erdos1160.FiniteOddNonsolvableCounts

/-!
# The nonsolvable simple divisors of 3780
-/

@[expose] public section

open Subgroup Equiv

namespace Erdos1160

private theorem false_of_simple_order3780 {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hns : ¬ Group.IsSolvable G) (hG : Nat.card G = 3780) : False := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 7 G := default
  have hP (T : Sylow 7 G) : Nat.card T = 7 ∧ T.index = 540 :=
    sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 540) hG (by decide)
  let N := normalizer (P : Set G)
  have hmul : Nat.card N * Nat.card (Sylow 7 G) = 3780 := by
    rw [P.card_eq_index_normalizer]
    exact N.card_mul_index.trans hG
  have hdiv : Nat.card (Sylow 7 G) ∣ 540 := (hP P).2 ▸ P.card_dvd_index
  have seven : ∀ d ∈ (540 : ℕ).divisors, d ≡ 1 [MOD 7] →
      d = 1 ∨ d = 15 ∨ d = 36 ∨ d = 540 := by decide +kernel
  have hN : Nat.card N = 105 := by
    rcases seven _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) (card_sylow_modEq_one 7 G) with
      h | h | h | h
    · exact (false_of_unique_prime_sylow hns P (hP P).1 h).elim
    · let e : Sylow 7 G ≃ Fin 15 := (Finite.equivFin _).trans (finCongr h)
      have he := normalizer_seven_dvd_of_faithful_even_fifteen_sylows
        (fun T => (hP T).1) e
        (simple_sylow_action_injective (fun T => (hP T).1) (by rw [h]; decide))
        (sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide)
          (e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (Sylow 7 G)))) P
      change Nat.card N ∣ 294 at he
      rw [h] at hmul
      exact ((by decide : ¬ 252 ∣ 294) ((show Nat.card N = 252 by omega) ▸ he)).elim
    · rw [h] at hmul
      omega
    · rw [h] at hmul
      have he : Nat.card N = 7 := by omega
      exact (false_of_coprime_prime_sylow_normalizer hns P (hP P).1 (by rw [he]; decide)).elim
  let f := P.toSubgroup.normalizerMonoidHom
  let C := centralizer (P : Set G)
  let : IsCyclic P := isCyclic_of_prime_card (hP P).1
  have hAut : Nat.card (MulAut P) = 6 := by rw [IsCyclic.card_mulAut, (hP P).1]; decide
  have him : Nat.card f.range ∣ 6 := hAut ▸ f.range.card_subgroup_dvd_card
  have hker : Nat.card f.ker = Nat.card C := by
    change Nat.card P.toSubgroup.normalizerMonoidHom.ker = _
    rw [Subgroup.normalizerMonoidHom_ker]
    exact Nat.card_congr (subgroupOfEquivOfLe (centralizer_le_normalizer (P : Set G))).toEquiv
  have hC : 5 ∣ Nat.card C := by
    have he := card_ker_mul_card_range f
    change Nat.card f.ker * Nat.card f.range = Nat.card N at he
    have hd : 5 ∣ Nat.card f.ker * Nat.card f.range := by rw [he, hN]; decide
    exact hker ▸ (Nat.prime_five.dvd_mul.mp hd).resolve_right
      (fun h => (by decide : ¬ 5 ∣ 6) (h.trans him))
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := C) 5 (n := 1) (by simpa using hC)
  let D := K.map C.subtype
  have hD : Nat.card D = 5 := (card_map_of_injective C.subtype_injective).trans (by simpa using hK)
  have hDC : D ≤ C := by
    rintro _ ⟨z, _, rfl⟩
    exact z.property
  let Q : Sylow 5 G := Sylow.ofCard D (by rw [hD, hG]; decide +kernel)
  have hQ (T : Sylow 5 G) : Nat.card T = 5 ∧ T.index = 756 :=
    sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 756) hG (by decide)
  have hPC : P.toSubgroup ≤ centralizer (Q : Set G) := le_centralizer_iff.mp hDC
  let M := normalizer (Q : Set G)
  have h7 : 7 ∣ Nat.card M := (hP P).1 ▸ card_dvd_of_le (hPC.trans (centralizer_le_normalizer _))
  have hprod : Nat.card M * Nat.card (Sylow 5 G) = 3780 := by
    rw [Q.card_eq_index_normalizer]
    exact M.card_mul_index.trans hG
  have h₁ : Nat.card (Sylow 5 G) ≠ 1 := fun h => false_of_unique_prime_sylow hns Q (hQ Q).1 h
  have h₆ : Nat.card (Sylow 5 G) ≠ 6 := by
    intro h
    have hd := card_dvd_of_injective _ (simple_sylow_action_injective (fun T => (hQ T).1)
      (by rw [h]; decide))
    rw [Nat.card_perm, h, hG] at hd
    exact (by decide : ¬ 3780 ∣ (6 : ℕ).factorial) hd
  have hd : Nat.card (Sylow 5 G) ∣ 756 := (hQ Q).2 ▸ Q.card_dvd_index
  have hM : Nat.card M = 3780 / Nat.card (Sylow 5 G) := by
    rw [← hprod, Nat.mul_div_cancel _ Nat.card_pos]
  have five : ∀ d ∈ (756 : ℕ).divisors, d ≡ 1 [MOD 5] → d ≠ 1 → d ≠ 6 →
      7 ∣ 3780 / d → d = 36 := by decide +kernel
  have h36 := five _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 5 G) h₁ h₆ (hM ▸ h7)
  rw [h36] at hM
  exact false_of_coprime_prime_sylow_normalizer hns Q (hQ Q).1 (by rw [hM]; decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
private theorem order3780_simple_divisor_cases : ∀ m ∈ (3780 : ℕ).divisors,
    m ∣ 1260 ∨ m.primeFactors.card ≤ 2 ∨ m = 756 ∨ m = 3780 ∨ m = 1890 ∨
    ∃ p ∈ m.primeFactors, ∀ d ∈ (m / p ^ m.factorization p).divisors, d ≡ 1 [MOD p] →
      d = 1 ∨ (m.factorization p = 1 ∧
        ((m / d).Coprime (p - 1) ∨ (d = p + 1 ∧ ¬ m / d ∣ p * (p - 1)))) := by
  decide +kernel

/-- Every nonsolvable simple group of order dividing 3780 has order sixty. -/
theorem card_eq_sixty_of_simple_dvd_3780 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hns : ¬ Group.IsSolvable G) (hd : Nat.card G ∣ 3780) : Nat.card G = 60 := by
  rcases order3780_simple_divisor_cases _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) with
    h | h | h | h | h | ⟨p, hp, h⟩
  · exact card_eq_sixty_of_simple_dvd_1260 hns h
  · exact (hns (isSolvable_of_primeFactors_card_le_two G h)).elim
  · exact (order756_not_simple h inferInstance).elim
  · exact (false_of_simple_order3780 hns h).elim
  · exact (false_of_exactly_one_factor_two hns (m := 945) h (by decide)).elim
  · obtain ⟨d, hd, hm, hgt, _, hprime⟩ := exists_simple_sylow_count hns rfl hp
    rcases h d hd hm with he | ⟨hv, hc | ⟨hs, hc⟩⟩
    · omega
    · exact ((hprime hv).1 hc).elim
    · exact (hc ((hprime hv).2 hs)).elim

end Erdos1160

/-- info: 'Erdos1160.card_eq_sixty_of_simple_dvd_3780' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_eq_sixty_of_simple_dvd_3780
