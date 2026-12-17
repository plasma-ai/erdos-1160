module

public import Erdos1160.PrimeCofactor
import Erdos1160.OrderFiftyFour
import Erdos1160.OrderFourHundredNinetyFive
import Erdos1160.OrderNinety
import Erdos1160.OrderSixtyNormalFive
import Erdos1160.OrderThirtySharp
import Erdos1160.OrderThreeHundredFifteen
import Erdos1160.OrderTwicePrimeSquare
import Mathlib.GroupTheory.Transfer

/-!
# Six counts from normal complements of odd order

Transfer produces the normal complement. Its normal subgroup of prime
order is characteristic there, so the whole group has a normal cyclic
Sylow subgroup. The prime-order action bound then applies.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem hasNormalPrime_of_twice_odd_complement (G : FiniteGrp.{0})
    {p m : ℕ} (hp : p.Prime) (hcop : p.Coprime m) (hodd : ¬ 2 ∣ p * m)
    (hNorm : ∀ H : FiniteGrp.{0}, Nat.card H = p * m → HasNormalPrime p H)
    (hG : Nat.card G = 2 * (p * m)) : HasNormalPrime p G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  have hP : Nat.card P = 2 ∧ P.index = p * m := by
    simpa only [pow_one] using sylow_card_index_of_card_eq_prime_pow_mul P
      (a := 1) (by simpa only [pow_one] using hG) hodd
  have hcyclic : IsCyclic P := isCyclic_of_prime_card hP.1
  have hmin : (Nat.card G).minFac = 2 :=
    (Nat.minFac_eq_two_iff _).mpr (hG ▸ dvd_mul_right 2 (p * m))
  let H := (MonoidHom.transferSylow P (hcyclic.normalizer_le_centralizer hmin)).ker
  have hcomp : H.IsComplement' (P : Subgroup G) := hcyclic.isComplement' hmin
  have hH : Nat.card H = p * m := hcomp.index_eq_card.symm.trans hP.2
  have hNormH : ∃ N : Subgroup H, N.Normal ∧ Nat.card N = p := hNorm (FiniteGrp.of H) hH
  obtain ⟨N, hn, hN⟩ := hNormH
  let : Fact p.Prime := ⟨hp⟩
  have hi : N.index = m := by
    have hh := N.card_mul_index
    rw [hN, hH] at hh
    exact Nat.mul_left_cancel hp.pos hh
  have hNpow : Nat.card N = p ^ 1 := by simpa only [pow_one] using hN
  let S : Sylow p H := (IsPGroup.of_card hNpow).toSylow
    (hi.symm ▸ hp.coprime_iff_not_dvd.mp hcop)
  let : N.Characteristic := S.characteristic_of_normal hn
  exact ⟨N.map H.subtype, inferInstance,
    (Subgroup.card_map_of_injective H.subtype_injective).trans hN⟩

private theorem g_le_of_normal_prime_and_action_cap {p m B : ℕ} (hp : p.Prime)
    (hcop : p.Coprime m)
    (hNorm : ∀ G : FiniteGrp.{0}, Nat.card G = p * m → HasNormalPrime p G)
    (hAct : ∀ Q : FiniteGrp.{0}, Nat.card Q = m →
      Nat.card (Q →* MulAut (CyclicPrime p)) ≤ B) : g (p * m) ≤ B * g m := by
  let : Fact p.Prime := ⟨hp⟩
  have horders : {G : FiniteGrp.{0} | Nat.card G = p * m} =
      {G : FiniteGrp.{0} | Nat.card G = p * m ∧ HasNormalPrime p G} := by
    ext G
    exact ⟨fun hG => ⟨hG, hNorm G hG⟩, And.left⟩
  calc
    _ = gWith (HasNormalPrime p) (p * m) := by
      unfold g gWith
      rw [horders]
    _ ≤ _ := normal_prime_classes_le_of_actions_le p m B hcop hAct

private theorem g_twice_odd_le_of_normal_prime_and_action_cap {p m B : ℕ} (hp : p.Prime)
    (hcop : p.Coprime (2 * m)) (hodd : ¬ 2 ∣ p * m)
    (hNorm : ∀ H : FiniteGrp.{0}, Nat.card H = p * m → HasNormalPrime p H)
    (hAct : ∀ Q : FiniteGrp.{0}, Nat.card Q = 2 * m →
      Nat.card (Q →* MulAut (CyclicPrime p)) ≤ B) : g (2 * (p * m)) ≤ B * g (2 * m) := by
  rw [mul_left_comm 2 p]
  exact g_le_of_normal_prime_and_action_cap hp hcop
    (fun G hG => hasNormalPrime_of_twice_odd_complement G hp
      (hcop.of_dvd_right (dvd_mul_left m 2)) hodd hNorm
      (hG.trans (mul_left_comm p 2 m))) hAct

private theorem hasNormalPrime_of_unique_count_fin {p m : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hcop : p.Coprime m)
    (hcount : ∀ d : Fin (m + 1), d.val ∣ m → d.val ≡ 1 [MOD p] → d.val = 1)
    (G : FiniteGrp.{0}) (hG : Nat.card G = p * m) : HasNormalPrime p G :=
  exists_normal_prime_of_unique_sylow_count hp hcop
    (fun d hd hc => hcount ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd hm hd)⟩ hd hc) hG

private theorem card_actions_le_of_sylow_prime_power {p q a k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hnd : ¬ q ∣ k) (hcop : (q ^ a).Coprime (p - 1))
    (Q : FiniteGrp.{0}) (hQ : Nat.card Q = q ^ a * k) :
    Nat.card (Q →* MulAut (CyclicPrime p)) ≤ k := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let R : Sylow q Q := default
  obtain ⟨hR, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul R hQ hnd
  exact (card_actions_on_prime_le_index_of_coprime p (R : Subgroup Q)
    (by rw [hR]; exact hcop)).trans_eq hi

private theorem g_six_mul_prime_le_twelve {p : ℕ} (hp : p.Prime) (hpl : 6 < p) :
    g (p * 6) ≤ 12 := by
  simpa only [g_six, Nat.reduceMul] using g_prime_mul_le_of_lt hp (by decide : 0 < 6) hpl

/-- The normal order-five subgroup and Sylow-three quotient actions give a bound of ten. -/
theorem g_ninety_le_ten : g 90 ≤ 10 := by
  have h := g_le_of_normal_prime_and_action_cap (p := 5) (m := 18) (B := 2)
    Nat.prime_five (by decide) (fun _ hG => exists_normal_five_of_card_ninety hG)
    (card_actions_le_of_sylow_prime_power (p := 5) (q := 3) (a := 2) (k := 2) Nat.prime_five Nat.prime_three
      (by decide) (by decide))
  exact h.trans (Nat.mul_le_mul_left 2 g_eighteen_le_five)

/-- At most seventy-two group classes have order 546. -/
theorem g_five_hundred_forty_six_le : g 546 ≤ 72 := by
  have h := g_twice_odd_le_of_normal_prime_and_action_cap (p := 13) (m := 21) (B := 6)
    (by decide) (by decide) (by decide)
    (hasNormalPrime_of_unique_count_fin (by decide) (by decide) (by decide) (by decide +kernel))
    (card_actions_le_of_sylow_prime_power (p := 13) (q := 7) (a := 1) (k := 6) (by decide) Nat.prime_seven
      (by decide) (by decide))
  exact h.trans (Nat.mul_le_mul_left 6 (g_six_mul_prime_le_twelve Nat.prime_seven (by decide)))

/-- At most one hundred eighty group classes have order 630. -/
theorem g_six_hundred_thirty_le : g 630 ≤ 180 := by
  have h := g_twice_odd_le_of_normal_prime_and_action_cap (p := 7) (m := 45) (B := 18)
    Nat.prime_seven (by decide) (by decide)
    (fun _ hG => exists_normal_seven_of_card_three_hundred_fifteen hG)
    (card_actions_le_of_sylow_prime_power (p := 7) (q := 5) (a := 1) (k := 18) Nat.prime_seven Nat.prime_five
      (by decide) (by decide))
  exact h.trans (Nat.mul_le_mul_left 18 g_ninety_le_ten)

/-- At most seventy-two group classes have order 858. -/
theorem g_eight_hundred_fifty_eight_le : g 858 ≤ 72 := by
  have h := g_twice_odd_le_of_normal_prime_and_action_cap (p := 13) (m := 33) (B := 6)
    (by decide) (by decide) (by decide)
    (hasNormalPrime_of_unique_count_fin (by decide) (by decide) (by decide) (by decide +kernel))
    (card_actions_le_of_sylow_prime_power (p := 13) (q := 11) (a := 1) (k := 6) (by decide) (by decide)
      (by decide) (by decide))
  exact h.trans (Nat.mul_le_mul_left 6 (g_six_mul_prime_le_twelve (by decide : Nat.Prime 11) (by decide)))

/-- At most eight group classes have order 870. -/
theorem g_eight_hundred_seventy_le : g 870 ≤ 8 := by
  let : Fact (Nat.Prime 29) := ⟨by decide⟩
  have h := g_twice_odd_le_of_normal_prime_and_action_cap (p := 29) (m := 15) (B := 2)
    (by decide) (by decide) (by decide)
    (hasNormalPrime_of_unique_count_fin (by decide) (by decide) (by decide) (by decide +kernel))
    (fun Q hQ => by
      obtain ⟨A, _, hA, _⟩ := exists_normal_cyclic_fifteen_of_card_thirty hQ
      have hi : A.index = 2 := by rw [A.index_eq_card_div, hQ, hA]
      exact (card_actions_on_prime_le_index_of_coprime 29 A (by rw [hA]; decide)).trans_eq hi)
  exact h.trans (Nat.mul_le_mul_left 2 g_thirty_le_four)

/-- At most sixty group classes have order 918. -/
theorem g_nine_hundred_eighteen_le : g 918 ≤ 60 := by
  have h := g_twice_odd_le_of_normal_prime_and_action_cap (p := 17) (m := 27) (B := 2)
    (by decide) (by decide) (by decide)
    (hasNormalPrime_of_unique_count_fin (by decide) (by decide) (by decide) (by decide +kernel))
    (card_actions_le_of_sylow_prime_power (p := 17) (q := 3) (a := 3) (k := 2) (by decide) Nat.prime_three
      (by decide) (by decide))
  exact h.trans (Nat.mul_le_mul_left 2 g_fifty_four_le_thirty)

/-- At most one hundred group classes have order 990. -/
theorem g_nine_hundred_ninety_le : g 990 ≤ 100 := by
  have h := g_twice_odd_le_of_normal_prime_and_action_cap (p := 11) (m := 45) (B := 10)
    (by decide) (by decide) (by decide)
    (fun _ hG => exists_normal_eleven_of_card_four_hundred_ninety_five hG)
    (card_actions_le_of_sylow_prime_power (p := 11) (q := 3) (a := 2) (k := 10) (by decide) Nat.prime_three
      (by decide) (by decide))
  exact h.trans (Nat.mul_le_mul_left 10 g_ninety_le_ten)

/--
info: 'Erdos1160.g_ninety_le_ten' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_ninety_le_ten

/--
info: 'Erdos1160.g_five_hundred_forty_six_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_five_hundred_forty_six_le

/--
info: 'Erdos1160.g_six_hundred_thirty_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_six_hundred_thirty_le

/--
info: 'Erdos1160.g_eight_hundred_fifty_eight_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_eight_hundred_fifty_eight_le

/--
info: 'Erdos1160.g_eight_hundred_seventy_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_eight_hundred_seventy_le

/--
info: 'Erdos1160.g_nine_hundred_eighteen_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_nine_hundred_eighteen_le

/--
info: 'Erdos1160.g_nine_hundred_ninety_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g_nine_hundred_ninety_le

end Erdos1160
