module

public import Erdos1160.Order1232SylowAction

import Erdos1160.OrderOneHundredTwelve
import Erdos1160.PrimeCofactor
import Erdos1160.PrimeSylowElements
import all Erdos1160.SolvableOrderFourHundredEighty

/-!
# The group count at order 1232

A count of prime-order elements and the conjugation action on Sylow seven
subgroups force a normal subgroup of order eleven. Its quotient has order
112, and restricting the action to a subgroup of order seven bounds the
number of extensions per quotient.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem eleven_divisors_of_one_hundred_twelve {d : ℕ} (hd : d ∣ 112)
    (hm : d ≡ 1 [MOD 11]) : d = 1 ∨ d = 56 := by
  have htest : ∀ x : Fin 113, (x : ℕ) ∣ 112 → (x : ℕ) ≡ 1 [MOD 11] →
      (x : ℕ) = 1 ∨ (x : ℕ) = 56 := by decide +kernel
  exact htest ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hm

private theorem seven_divisors_of_one_hundred_seventy_six {d : ℕ} (hd : d ∣ 176)
    (hm : d ≡ 1 [MOD 7]) : d = 1 ∨ d = 8 ∨ d = 22 ∨ d = 176 := by
  have htest : ∀ x : Fin 177, (x : ℕ) ∣ 176 → (x : ℕ) ≡ 1 [MOD 7] →
      (x : ℕ) = 1 ∨ (x : ℕ) = 8 ∨ (x : ℕ) = 22 ∨ (x : ℕ) = 176 := by decide +kernel
  exact htest ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hm

variable {G : Type*} [Group G] [Finite G]

private theorem normal_eleven_of_small_cofactor {k : ℕ} (hG : Nat.card G = 11 * k)
    (hk : k ∣ 112) (h56 : ¬ 56 ∣ k) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 11 := by
  have hp : Nat.Prime 11 := by decide
  have hc : Nat.Coprime 11 k := hp.coprime_iff_not_dvd.mpr
    (fun hd => (by decide : ¬ 11 ∣ 112) (hd.trans hk))
  apply exists_normal_prime_of_unique_sylow_count hp hc _ hG
  intro d hd hm
  rcases eleven_divisors_of_one_hundred_twelve (hd.trans hk) hm with h | h
  · exact h
  · exact (h56 (h ▸ hd)).elim

private theorem normal_eleven_lift_small_kernel (K : Subgroup G) [K.Normal]
    (hK : Nat.card K ≤ 8)
    (hQ : ∃ P : Subgroup (G ⧸ K), P.Normal ∧ Nat.card P = 11) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 11 := by
  obtain ⟨P, hPnormal, hP⟩ := hQ
  have hp : Nat.Prime 11 := by decide
  have hc : Nat.Coprime 11 (Nat.card K) := hp.coprime_iff_not_dvd.mpr
    (fun hd => by have hle := Nat.le_of_dvd Nat.card_pos hd; omega)
  apply normal_prime_of_quotient_prime K hp rfl hc _ P hPnormal hP
  intro d hd hm
  have hle := Nat.le_of_dvd Nat.card_pos hd
  change d % 11 = 1 at hm
  omega

private theorem normal_eleven_of_one_sylow_seven [Fact (Nat.Prime 7)] (hG : Nat.card G = 616 ∨ Nat.card G = 1232)
    (hP : ∀ P : Sylow 7 G, Nat.card P = 7) (h1 : Nat.card (Sylow 7 G) = 1) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 11 := by
  let P : Sylow 7 G := default
  let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp h1.le
  let : (P : Subgroup G).Normal := P.normal_of_subsingleton
  apply normal_eleven_lift_small_kernel (P : Subgroup G) (by rw [hP P]; decide)
  have hQ : Nat.card (G ⧸ (P : Subgroup G)) = Nat.card G / 7 := by
    rw [← P.index_eq_card, P.index_eq_card_div, hP P]
  rcases hG with h | h
  · rw [h] at hQ
    exact normal_eleven_of_small_cofactor (k := 8) hQ (by decide) (by decide)
  · rw [h] at hQ
    exact normal_eleven_of_small_cofactor (k := 16) hQ (by decide) (by decide)

private theorem sylow_seven_eleven_element_count [Fact (Nat.Prime 7)] [Fact (Nat.Prime 11)]
    (hP : ∀ P : Sylow 7 G, Nat.card P = 7) (hQ : ∀ Q : Sylow 11 G, Nat.card Q = 11) :
    Nat.card (Sylow 7 G) * 6 + Nat.card (Sylow 11 G) * 10 ≤ Nat.card G := by
  have hseven := sylow_card_mul_pred_le_card_orderOf hP
  have heleven := sylow_card_mul_pred_le_card_orderOf hQ
  have hadd := Set.ncard_add_ncard_compl ({x : G | orderOf x = 7} : Set G)
  change Nat.card {x : G // orderOf x = 7} + Nat.card {x : G // orderOf x ≠ 7} = Nat.card G at hadd
  let f (x : {g : G // orderOf g = 11}) : {g : G // orderOf g ≠ 7} :=
    ⟨x, by rw [x.property]; decide⟩
  have hf : Function.Injective f := by
    intro x y h
    exact Subtype.ext (congrArg (fun z : {g : G // orderOf g ≠ 7} => (z : G)) h)
  have hle := Nat.card_le_card_of_injective f hf
  change Nat.card {x : G // orderOf x = 11} ≤ Nat.card {x : G // orderOf x ≠ 7} at hle
  omega

private theorem normal_eleven_at_order616 (hG : Nat.card G = 616) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 11 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 7 G := default
  let Q : Sylow 11 G := default
  have hP (T : Sylow 7 G) : Nat.card T = 7 ∧ T.index = 88 :=
    sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 88) hG (by decide)
  have hQ (T : Sylow 11 G) : Nat.card T = 11 ∧ T.index = 56 :=
    sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 56) hG (by decide)
  have hQdvd : Nat.card (Sylow 11 G) ∣ 56 := (hQ Q).2 ▸ Q.card_dvd_index
  rcases eleven_divisors_of_one_hundred_twelve (hQdvd.trans (by decide))
      (card_sylow_modEq_one 11 G) with h1 | h56
  · let : Subsingleton (Sylow 11 G) := Finite.card_le_one_iff_subsingleton.mp h1.le
    exact ⟨Q, Q.normal_of_subsingleton, (hQ Q).1⟩
  · have hPdvd : Nat.card (Sylow 7 G) ∣ 88 := (hP P).2 ▸ P.card_dvd_index
    rcases seven_divisors_of_one_hundred_seventy_six (hPdvd.trans (by decide))
        (card_sylow_modEq_one 7 G) with h | h | h | h
    · exact normal_eleven_of_one_sylow_seven (Or.inl hG) (fun T => (hP T).1) h
    · exact normal_eleven_of_eight_sylow_seven (Or.inl hG) (fun T => (hP T).1) h
    · have he := sylow_seven_eleven_element_count (fun T => (hP T).1) (fun T => (hQ T).1)
      rw [h, h56, hG] at he
      omega
    · exact ((by decide : ¬ 176 ∣ 88) (h ▸ hPdvd)).elim

/-- Every group of order 1232 has a normal subgroup of order eleven. -/
theorem order1232_has_normal_eleven (G : FiniteGrp.{0}) (hG : Nat.card G = 1232) :
    HasNormalPrime 11 G := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 7 G := default
  let Q : Sylow 11 G := default
  have hP (T : Sylow 7 G) : Nat.card T = 7 ∧ T.index = 176 :=
    sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 176) hG (by decide)
  have hQ (T : Sylow 11 G) : Nat.card T = 11 ∧ T.index = 112 :=
    sylow_card_index_of_card_eq_prime_pow_mul T (a := 1) (k := 112) hG (by decide)
  have hQdvd : Nat.card (Sylow 11 G) ∣ 112 := (hQ Q).2 ▸ Q.card_dvd_index
  rcases eleven_divisors_of_one_hundred_twelve hQdvd (card_sylow_modEq_one 11 G) with h1 | h56
  · let : Subsingleton (Sylow 11 G) := Finite.card_le_one_iff_subsingleton.mp h1.le
    exact ⟨Q, Q.normal_of_subsingleton, (hQ Q).1⟩
  · have hPdvd : Nat.card (Sylow 7 G) ∣ 176 := (hP P).2 ▸ P.card_dvd_index
    rcases seven_divisors_of_one_hundred_seventy_six hPdvd
        (card_sylow_modEq_one 7 G) with h | h | h | h
    · exact normal_eleven_of_one_sylow_seven (Or.inr hG) (fun T => (hP T).1) h
    · exact normal_eleven_of_eight_sylow_seven (Or.inr hG) (fun T => (hP T).1) h
    · obtain ⟨K, hn, hK⟩ := order1232_binary_kernel_of_twenty_two_sylow_seven hG
        (fun T => (hP T).1) h
      let : K.Normal := hn
      have hQ : Nat.card (G ⧸ K) = 1232 / Nat.card K := by
        rw [← K.index_eq_card, K.index_eq_card_div, hG]
      apply normal_eleven_lift_small_kernel K (by rcases hK with h' | h' | h' <;> rw [h'] <;> decide)
      rcases hK with h2 | h4 | h8
      · rw [h2] at hQ
        exact normal_eleven_at_order616 hQ
      · rw [h4] at hQ
        exact normal_eleven_of_small_cofactor (k := 28) hQ (by decide) (by decide)
      · rw [h8] at hQ
        exact normal_eleven_of_small_cofactor (k := 14) hQ (by decide) (by decide)
    · have he := sylow_seven_eleven_element_count (fun T => (hP T).1) (fun T => (hQ T).1)
      rw [h, h56, hG] at he
      omega

private theorem card_order_one_hundred_twelve_actions_on_eleven_le (P : FiniteGrp.{0})
    (hP : Nat.card P = 112) : Nat.card (P →* MulAut (CyclicPrime 11)) ≤ 16 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let S : Sylow 7 P := default
  obtain ⟨hS, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul S (a := 1) (k := 16) hP (by decide)
  have hcop : (Nat.card S).Coprime (11 - 1) := by rw [hS]; decide
  exact (card_actions_on_prime_le_index_of_coprime 11 (S : Subgroup P) hcop).trans_eq hidx

/-- At most 1120 isomorphism classes of groups have order 1232. -/
theorem order1232_le : g 1232 ≤ 1120 := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  have horders : {G : FiniteGrp.{0} | Nat.card G = 1232} =
      {G : FiniteGrp.{0} | Nat.card G = 1232 ∧ HasNormalPrime 11 G} := by
    ext G
    exact ⟨fun h => ⟨h, order1232_has_normal_eleven G h⟩, And.left⟩
  calc
    g 1232 = gWith (HasNormalPrime 11) 1232 := by unfold g gWith; rw [horders]
    _ ≤ 16 * g 112 := normal_prime_classes_le_of_actions_le 11 112 16 (by decide)
      card_order_one_hundred_twelve_actions_on_eleven_le
    _ ≤ 1120 := Nat.mul_le_mul_left 16 g_one_hundred_twelve_le_seventy

end Erdos1160

/-- info: 'Erdos1160.order1232_has_normal_eleven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1232_has_normal_eleven

/-- info: 'Erdos1160.order1232_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1232_le
