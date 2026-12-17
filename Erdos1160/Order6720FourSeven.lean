module

public import Erdos1160.Order1260SimpleDivisors
import all Erdos1160.Order1260SimpleDivisors
import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order6720

private theorem cycleLength_ge_seven_sum (s : Multiset ℕ) (h : ∀ n ∈ s, 7 ≤ n) :
    7 * s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (Multiset.mem_cons_self _ _)
    have hs := ih (fun n hn => h n (Multiset.mem_cons_of_mem hn))
    simp only [Multiset.card_cons, Multiset.sum_cons]
    omega

private theorem odd_sign_of_order_twenty_eight (w : Perm (Fin 35)) (hw : orderOf w = 28)
    (hfree : ∀ i, (w ^ 4) i ≠ i) : Perm.sign w = -1 := by
  classical
  have hd (n : ℕ) (hn : n ∈ w.cycleType) : n = 7 ∨ n = 14 ∨ n = 28 := by
    have hnd : n ∣ 28 := hw ▸ Perm.dvd_of_mem_cycleType hn
    have hsmall : ¬ n ∣ 4 := by
      intro h4
      obtain ⟨c, d, rfl, hcd, hc, hcard⟩ := Perm.mem_cycleType_iff.mp hn
      have hco := hc.orderOf.trans hcard
      obtain ⟨x, hx, _⟩ := hc
      have hd := (hcd x).resolve_left hx
      have hpow : c ^ 4 = 1 := orderOf_dvd_iff_pow_eq_one.mp (hco.symm ▸ h4)
      exact hfree x (by rw [hcd.commute.mul_pow, hpow, one_mul]; exact Perm.pow_apply_eq_self_of_apply_eq_self hd 4)
    have hm := Nat.mem_divisors.mpr ⟨hnd, (by decide : 28 ≠ 0)⟩
    have htab : ∀ n ∈ (28 : ℕ).divisors, ¬ n ∣ 4 → n = 7 ∨ n = 14 ∨ n = 28 := by decide
    exact htab n hm hsmall
  have h28 : 28 ∈ w.cycleType := by
    by_contra hn
    have hh : w.cycleType.lcm ∣ 14 := Multiset.lcm_dvd.mpr fun n h => by
      rcases hd n h with rfl | rfl | rfl
      · decide
      · decide
      · exact (hn h).elim
    rw [Perm.lcm_cycleType, hw] at hh
    exact (by decide : ¬ 28 ∣ 14) hh
  have hfix : w.support = Finset.univ := by
    ext x
    simp only [Finset.mem_univ, iff_true, Perm.mem_support]
    intro he
    exact hfree x (Perm.pow_apply_eq_self_of_apply_eq_self he 4)
  have hsum : w.cycleType.sum = 35 := by rw [Perm.sum_cycleType, hfix]; simp
  let r := w.cycleType.erase 28
  have heq : 28 ::ₘ r = w.cycleType := Multiset.cons_erase h28
  have hrs : r.sum = 7 := by rw [← heq, Multiset.sum_cons] at hsum; omega
  have hrc := cycleLength_ge_seven_sum r fun n hn => by
    have h := hd n (Multiset.mem_of_mem_erase hn)
    omega
  have hnz : r.card ≠ 0 := by
    intro h
    rw [Multiset.card_eq_zero.mp h, Multiset.sum_zero] at hrs
    omega
  have hc : w.cycleType.card = 2 := by rw [← heq, Multiset.card_cons]; omega
  rw [Perm.sign_of_cycleType, hsum, hc]
  decide

/-- An element of order four cannot centralize an element of order seven in this action. -/
theorem seven_not_dvd_four_centralizer {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 6720) (f : G →* Perm (Fin 35)) (hf : Function.Injective f)
    (hfree : ∀ y : G, orderOf y = 7 → ∀ i, f y i ≠ i) (x : G) (hx : orderOf x = 4) :
    ¬ 7 ∣ Nat.card (centralizer ({x} : Set G)) := by
  intro hd
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := centralizer ({x} : Set G)) 7 hd
  have hz' : orderOf (z : G) = 7 := (orderOf_coe z).trans hz
  have hcomm : Commute x (z : G) := (mem_centralizer_singleton_iff.mp z.property).symm
  let w := x * (z : G)
  have hw : orderOf w = 28 := by
    change orderOf (x * (z : G)) = 28
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hz']; decide), hx, hz']
  have hw4 : orderOf (w ^ 4) = 7 := by rw [orderOf_pow, hw]; decide
  have hsign := odd_sign_of_order_twenty_eight (f w) ((orderOf_injective f hf w).trans hw)
    (fun i => by rw [← map_pow]; exact hfree _ hw4 i)
  have hone := sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide) f w
  exact (by decide : (1 : ℤˣ) ≠ -1) (hone.symm.trans hsign)

end Erdos1160.Order6720
