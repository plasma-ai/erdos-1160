module

public import Erdos1160.OrderFiveHundredFourSimpleIndex

/-!
# Sylow orders and counts for a simple group of order five hundred four

A proper Sylow normalizer has index at least nine. The Sylow congruences
then force the numbers of Sylow three and Sylow seven subgroups.
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

/-- A Sylow two subgroup at order five hundred four has order eight. -/
theorem sylowTwo_card_of_order504 [Fact (Nat.Prime 2)] (hG : Nat.card G = 504)
    (P : Sylow 2 G) : Nat.card P = 8 :=
  (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 63) hG (by decide)).1

/-- A Sylow three subgroup at order five hundred four has order nine. -/
theorem sylowThree_card_of_order504 [Fact (Nat.Prime 3)] (hG : Nat.card G = 504)
    (P : Sylow 3 G) : Nat.card P = 9 :=
  (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 56) hG (by decide)).1

/-- A Sylow seven subgroup at order five hundred four has order seven. -/
theorem sylowSeven_card_of_order504 [Fact (Nat.Prime 7)] (hG : Nat.card G = 504)
    (P : Sylow 7 G) : Nat.card P = 7 :=
  (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 72) hG (by decide)).1

variable [IsSimpleGroup G]

private theorem nine_le_card_sylow_of_order504 (hG : Nat.card G = 504)
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) (hP : Nat.card P ≠ 1)
    (hP' : Nat.card P ≠ 504) : 9 ≤ Nat.card (Sylow p G) := by
  rw [P.card_eq_index_normalizer]
  apply order_five_hundred_four_simple_index_ge_nine hG
  intro hn
  let : (P : Subgroup G).Normal := Subgroup.normalizer_eq_top_iff.mp hn
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup G) with h | h
  · exact hP ((Subgroup.eq_bot_iff_card _).mp h)
  · exact hP' (by rw [show (P : Subgroup G) = ⊤ from h, Subgroup.card_top, hG])

/-- A simple group of order five hundred four has twenty-eight Sylow three subgroups. -/
theorem order_five_hundred_four_simple_card_sylow_three [Fact (Nat.Prime 3)]
    (hG : Nat.card G = 504) : Nat.card (Sylow 3 G) = 28 := by
  let P : Sylow 3 G := default
  obtain ⟨hP, hindex⟩ :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 56) hG (by decide)
  have hd : Nat.card (Sylow 3 G) ∣ 56 := hindex ▸ P.card_dvd_index
  have hl := nine_le_card_sylow_of_order504 hG P (hP ▸ by decide) (hP ▸ by decide)
  have hm := card_sylow_modEq_one 3 G
  change Nat.card (Sylow 3 G) % 3 = 1 at hm
  have hcases : ∀ n : Fin 57, n.val ∣ 56 → 9 ≤ n.val → n.val % 3 = 1 → n.val = 28 := by
    decide +kernel
  exact hcases ⟨Nat.card (Sylow 3 G), Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hl hm

/-- A simple group of order five hundred four has thirty-six Sylow seven subgroups. -/
theorem order_five_hundred_four_simple_card_sylow_seven [Fact (Nat.Prime 7)]
    (hG : Nat.card G = 504) : Nat.card (Sylow 7 G) = 36 := by
  let P : Sylow 7 G := default
  obtain ⟨hP, hindex⟩ :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 72) hG (by decide)
  have hd : Nat.card (Sylow 7 G) ∣ 72 := hindex ▸ P.card_dvd_index
  have hl := nine_le_card_sylow_of_order504 hG P (hP ▸ by decide) (hP ▸ by decide)
  have hm := card_sylow_modEq_one 7 G
  change Nat.card (Sylow 7 G) % 7 = 1 at hm
  have hcases : ∀ n : Fin 73, n.val ∣ 72 → 9 ≤ n.val → n.val % 7 = 1 → n.val = 36 := by
    decide +kernel
  exact hcases ⟨Nat.card (Sylow 7 G), Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd hl hm

/-- Each Sylow three normalizer in a simple group of order five hundred four has order eighteen. -/
theorem order_five_hundred_four_simple_card_normalizer_three [Fact (Nat.Prime 3)]
    (hG : Nat.card G = 504) (P : Sylow 3 G) :
    Nat.card (Subgroup.normalizer (P : Set G)) = 18 := by
  have h := (Subgroup.normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, order_five_hundred_four_simple_card_sylow_three hG, hG] at h
  omega

/-- Each Sylow seven normalizer in a simple group of order five hundred four has order fourteen. -/
theorem order_five_hundred_four_simple_card_normalizer_seven [Fact (Nat.Prime 7)]
    (hG : Nat.card G = 504) (P : Sylow 7 G) :
    Nat.card (Subgroup.normalizer (P : Set G)) = 14 := by
  have h := (Subgroup.normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, order_five_hundred_four_simple_card_sylow_seven hG, hG] at h
  omega

end Erdos1160

/-- info: 'Erdos1160.order_five_hundred_four_simple_card_normalizer_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_five_hundred_four_simple_card_normalizer_three

/-- info: 'Erdos1160.order_five_hundred_four_simple_card_normalizer_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_five_hundred_four_simple_card_normalizer_seven
