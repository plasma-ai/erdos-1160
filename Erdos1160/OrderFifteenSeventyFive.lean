module

public import Erdos1160.NormalPrime

import Erdos1160.PrimeSquareSylowSplitCount
import Erdos1160.SmallNonmaximalPrimePowers
import Erdos1160.SolvableNormalElementary
import all Erdos1160.SolvableOrderFourHundredEighty
import Mathlib.Tactic.IntervalCases

/-!
# Groups of order 1575

The odd-order solvability criterion applies since the prime exponents are
at most two. In a quotient by an elementary abelian normal subgroup of order
3, 5, 9, or 25, a normal subgroup of order seven lifts through a unique
Sylow seven subgroup of its preimage.
-/

@[expose] public section

namespace Erdos1160

private theorem prime_factors_of_order1575 {p : ℕ} (hp : p.Prime) (hd : p ∣ 1575) :
    p = 3 ∨ p = 5 ∨ p = 7 := by
  have hd' : p ∣ 3 ^ 2 * 5 ^ 2 * 7 := hd
  have heq {q : ℕ} (hq : q.Prime) (h : p ∣ q) : p = q :=
    ((Nat.dvd_prime hq).mp h).resolve_left hp.ne_one
  rcases hp.dvd_mul.mp hd' with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · exact Or.inl (heq Nat.prime_three (hp.dvd_of_dvd_pow h))
    · exact Or.inr (Or.inl (heq Nat.prime_five (hp.dvd_of_dvd_pow h)))
  · exact Or.inr (Or.inr (heq Nat.prime_seven h))

private theorem order1575_elementary_sizes {p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hd : p ^ r ∣ 1575) :
    p ^ r = 7 ∨ (p ^ r = 3 ∨ p ^ r = 5 ∨ p ^ r = 9 ∨ p ^ r = 25) := by
  have hpdiv : p ∣ 1575 := (dvd_pow_self p hr.ne').trans hd
  rcases prime_factors_of_order1575 hp hpdiv with rfl | rfl | rfl
  · have hle : r ≤ 2 := by
      by_contra! hn
      exact (by decide : ¬ 3 ^ 3 ∣ 1575) ((pow_dvd_pow 3 hn).trans hd)
    interval_cases r <;> decide
  · have hle : r ≤ 2 := by
      by_contra! hn
      exact (by decide : ¬ 5 ^ 3 ∣ 1575) ((pow_dvd_pow 5 hn).trans hd)
    interval_cases r <;> decide
  · have hle : r ≤ 1 := by
      by_contra! hn
      exact (by decide : ¬ 7 ^ 2 ∣ 1575) ((pow_dvd_pow 7 hn).trans hd)
    exact Or.inl (by rw [show r = 1 by omega]; decide)

private theorem unique_seven_count_of_small_odd {k : ℕ}
    (hk : k = 3 ∨ k = 5 ∨ k = 9 ∨ k = 25) (d : ℕ) (hd : d ∣ k)
    (hm : d ≡ 1 [MOD 7]) : d = 1 := by
  have hle := Nat.le_of_dvd (show 0 < k by omega) hd
  change d % 7 = 1 % 7 at hm
  have hc : d = 1 ∨ d = 8 ∨ d = 15 ∨ d = 22 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · rfl
  all_goals
    rcases hk with rfl | rfl | rfl | rfl
    all_goals exact ((by decide : ¬ _ ∣ _) hd).elim

private theorem order1575_solvable (G : FiniteGrp.{0}) (hG : Nat.card G = 1575) :
    Group.IsSolvable G := by
  apply isSolvable_of_small_nonmaximal_prime_powers G (hG.symm ▸ (by decide : Odd 1575))
  rw [hG]
  intro p _ hp _ _ _ hp3
  have hpdiv := (dvd_pow_self p (by decide : 3 ≠ 0)).trans hp3
  rcases prime_factors_of_order1575 hp hpdiv with rfl | rfl | rfl
  all_goals exact (by decide : ¬ _ ^ 3 ∣ 1575) hp3

private theorem normal_seven_of_solvable_order_dvd_1575 (n : ℕ) :
    ∀ G : FiniteGrp.{0}, Nat.card G = n → n ∣ 1575 → 7 ∣ n →
      Group.IsSolvable G → HasNormalPrime 7 G := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G hG hdiv hseven hsolve
    have hnpos : 0 < n := Nat.pos_of_dvd_of_pos hdiv (by decide)
    let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp
      (hG.symm ▸ lt_of_lt_of_le (by decide : 1 < 7) (Nat.le_of_dvd hnpos hseven))
    let : Group.IsSolvable G := hsolve
    obtain ⟨N, p, r, hnormal, hp, hr, ⟨e⟩⟩ := exists_normal_elementary_abelian (G := G)
    let : N.Normal := hnormal
    have hN : Nat.card N = p ^ r := by
      rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd,
        Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    have hNdvd : Nat.card N ∣ n := hG ▸ N.card_subgroup_dvd_card
    have hd : p ^ r ∣ 1575 := hN ▸ hNdvd.trans hdiv
    have hsizes := order1575_elementary_sizes hp hr hd
    rw [← hN] at hsizes
    rcases hsizes with hNseven | hsmall
    · exact ⟨N, hnormal, hNseven⟩
    have hNseven : ¬ 7 ∣ Nat.card N := by
      rcases hsmall with h | h | h | h <;> rw [h] <;> decide
    have hNgt : 1 < Nat.card N := by omega
    have hmul : Nat.card N * N.index = n := N.card_mul_index.trans hG
    have hidiv : N.index ∣ n := hG ▸ N.index_dvd_card
    have hiseven : 7 ∣ N.index :=
      (Nat.prime_seven.dvd_mul.mp (hmul.symm ▸ hseven)).resolve_left hNseven
    have hipos : 0 < N.index := by rw [N.index_eq_card]; exact Nat.card_pos
    have hilt : N.index < n := calc
      N.index = 1 * N.index := (one_mul _).symm
      _ < Nat.card N * N.index := Nat.mul_lt_mul_of_pos_right hNgt hipos
      _ = n := hmul
    let Q := FiniteGrp.of (G ⧸ N)
    let : Group.IsSolvable Q := inferInstanceAs (Group.IsSolvable (G ⧸ N))
    obtain ⟨T, hTnormal, hT⟩ := ih N.index hilt Q N.index_eq_card.symm
      (hidiv.trans hdiv) hiseven inferInstance
    exact normal_prime_of_quotient_prime N Nat.prime_seven rfl
      (Nat.prime_seven.coprime_iff_not_dvd.mpr hNseven)
      (unique_seven_count_of_small_odd hsmall) T hTnormal hT

/-- Every group of order 1575 has a normal subgroup of order seven. -/
theorem normal_seven_of_order1575 (G : FiniteGrp.{0}) (hG : Nat.card G = 1575) :
    HasNormalPrime 7 G :=
  normal_seven_of_solvable_order_dvd_1575 1575 G hG (dvd_refl 1575) (by decide)
    (order1575_solvable G hG)

/-- There are at most 8100 isomorphism classes of groups of order 1575. -/
theorem g_fifteen_seventy_five_le : g 1575 ≤ 8100 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have horders : {G : FiniteGrp.{0} | Nat.card G = 1575} =
      {G : FiniteGrp.{0} | Nat.card G = 1575 ∧ HasNormalPrime 7 G} := by
    ext G
    exact ⟨fun h => ⟨h, normal_seven_of_order1575 G h⟩, And.left⟩
  calc
    g 1575 = gWith (HasNormalPrime 7) 1575 := by unfold g gWith; rw [horders]
    _ ≤ 225 * g 225 := normal_prime_classes_le 7 225 (by decide)
    _ ≤ 8100 := Nat.mul_le_mul_left 225 g_two_hundred_twenty_five_le

end Erdos1160

/-- info: 'Erdos1160.normal_seven_of_order1575' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_seven_of_order1575

/-- info: 'Erdos1160.g_fifteen_seventy_five_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_fifteen_seventy_five_le
