module

public import Erdos1160.PrimeSylowElements
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Erdos1160

/-- A group of order twelve has a characteristic Sylow subgroup of order three or four. -/
theorem exists_characteristic_three_or_four_of_card_twelve {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 12) :
    ∃ H : Subgroup G, H.Characteristic ∧ (Nat.card H = 3 ∨ Nat.card H = 4) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hG' : Nat.card G = 2 ^ 2 * 3 := hG
  have hthree (P : Sylow 3 G) : Nat.card P = 3 ∧ P.index = 4 :=
    sylow_card_index_of_card_eq_two_pow_mul_prime P (by decide) hG'
  let P : Sylow 3 G := default
  have hd := P.card_dvd_index.trans (dvd_of_eq (hthree P).2)
  have hs : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 := by
    have hd' : Nat.card (Sylow 3 G) ∣ 2 ^ 2 := hd
    obtain ⟨r, hr, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd'
    have hm := card_sylow_modEq_one 3 G
    rw [he] at hm ⊢
    interval_cases r <;> norm_num [Nat.ModEq] at *
  rcases hs with hs | hs
  · let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp hs.le
    exact ⟨P, inferInstance, Or.inl (hthree P).1⟩
  · have hthreeElements := sylow_card_mul_pred_le_card_orderOf (fun R : Sylow 3 G => (hthree R).1)
    rw [hs] at hthreeElements
    let Q := {x : G | orderOf x ≠ 3}
    have hQ : Q.ncard ≤ 4 := by
      have hsum := Set.ncard_add_ncard_compl ({x : G | orderOf x = 3} : Set G)
      change Nat.card {x : G // orderOf x = 3} + Q.ncard = Nat.card G at hsum
      omega
    have htwo (R : Sylow 2 G) : Nat.card R = 4 :=
      (sylow_card_index_of_card_eq_prime_pow_mul R hG' (by decide)).1
    have hident (R : Sylow 2 G) : (R : Set G) = Q := by
      have hR : (R : Set G).ncard = 4 := htwo R
      apply Set.eq_of_subset_of_ncard_le _ (hR ▸ hQ)
      intro x hx hx'
      have hd := (R : Subgroup G).orderOf_dvd_natCard hx
      rw [htwo R, hx'] at hd
      exact (by decide : ¬ 3 ∣ 4) hd
    let : Subsingleton (Sylow 2 G) :=
      ⟨fun R S => Sylow.ext (SetLike.coe_injective ((hident R).trans (hident S).symm))⟩
    let R : Sylow 2 G := default
    exact ⟨R, inferInstance, Or.inr (htwo R)⟩

end Erdos1160

/-- info: 'Erdos1160.exists_characteristic_three_or_four_of_card_twelve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_characteristic_three_or_four_of_card_twelve
