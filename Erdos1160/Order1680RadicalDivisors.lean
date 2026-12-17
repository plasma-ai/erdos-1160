module

public import Erdos1160.NormalPrime
public import Erdos1160.SylowCore

import Erdos1160.FifteenRadicalFree
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.FourSylowThree
import Erdos1160.Order840FifteenNormalizer
import Erdos1160.Order840Sylow
import Erdos1160.Order792Sylow
import Erdos1160.OrderFourHundredTwenty
import Erdos1160.OrderOneHundredFive
import Erdos1160.OrderTwoHundredTen
import Mathlib.NumberTheory.Divisors

/-!
# Radical-free proper divisors of 1680

The Sylow seven actions with eight and fifteen points give small stabilizer
bounds. Their kernels are solvable because they have orders dividing thirty
or sixteen. The action on 120 Sylow subgroups has kernel of order at most two.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

private theorem false_of_normal_prime_of_order1680_radical_free {G : Type*} [Group G] [Finite G]
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    {p : ℕ} (hp : p.Prime) (h : ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p) : False := by
  obtain ⟨N, hN, hcard⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  let : Group.IsNilpotent N :=
    (IsPGroup.of_card (p := p) (n := 1) (by simpa only [pow_one] using hcard)).isNilpotent
  have he := congrArg (fun K : Subgroup G => Nat.card K) (hrad N hN inferInstance)
  rw [hcard, Subgroup.card_bot] at he
  exact hp.ne_one he

private theorem order1680_card_eq_sixty_or_one_twenty_of_dvd_240 (G : FiniteGrp.{0})
    (hdiv : Nat.card G ∣ 240) (hpos : 1 < Nat.card G)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    Nat.card G = 60 ∨ Nat.card G = 120 := by
  have hns : ¬ Group.IsSolvable G := by
    intro hs
    let : Group.IsSolvable G := hs
    have ht := hrad (⊤ : Subgroup G) inferInstance inferInstance
    have he := congrArg (fun N : Subgroup G => Nat.card N) ht
    rw [Subgroup.card_top, Subgroup.card_bot] at he
    exact hpos.ne' he
  have hcases : ∀ n ∈ (240 : ℕ).divisors,
      n.primeFactors.card ≤ 2 ∨ ∃ a ∈ Finset.range 5, n = 2 ^ a * 15 := by
    decide +kernel
  rcases hcases _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) with hp | ⟨a, _, hcard⟩
  · exact (hns (isSolvable_of_primeFactors_card_le_two G hp)).elim
  · rcases nonempty_mulEquiv_alternating_or_symmetric_five_of_card_two_pow_mul_fifteen
      hcard hns hrad with e | e
    · left
      rw [Nat.card_congr (Classical.choice e).toEquiv, nat_card_alternatingGroup, Nat.card_fin]
      decide
    · right
      rw [Nat.card_congr (Classical.choice e).toEquiv, Nat.card_perm, Nat.card_fin]
      decide

private theorem order1680_card_normalizer_mul_sylow_seven_card {G : Type*} [Group G]
    [Finite G] [Fact (Nat.Prime 7)] (P : Sylow 7 G) :
    Nat.card (normalizer (P : Set G)) * Nat.card (Sylow 7 G) = Nat.card G := by
  rw [P.card_eq_index_normalizer, Subgroup.card_mul_index]

private theorem order1680_card_normalizer_dvd_of_sylow_seven_count {G : Type*} [Group G]
    [Finite G] [Fact (Nat.Prime 7)] (P : Sylow 7 G) (hdiv : Nat.card G ∣ 1680)
    {s d : ℕ} (hs : Nat.card (Sylow 7 G) = s) (hspos : 0 < s) (hd : d * s = 1680) :
    Nat.card (normalizer (P : Set G)) ∣ d := by
  have hprod : Nat.card (normalizer (P : Set G)) * s = Nat.card G := by
    rw [← hs, order1680_card_normalizer_mul_sylow_seven_card P]
  apply (Nat.mul_dvd_mul_iff_right hspos).mp
  rw [hprod, hd]
  exact hdiv

private theorem order1680_sylow_seven_kernel_solvable (G : FiniteGrp.{0})
    [Fact (Nat.Prime 7)] (hdiv : Nat.card G ∣ 1680)
    (hP : ∀ P : Sylow 7 G, Nat.card P = 7)
    (hs : Nat.card (Sylow 7 G) = 8 ∨ Nat.card (Sylow 7 G) = 15 ∨
      Nat.card (Sylow 7 G) = 120) :
    Group.IsSolvable (MulAction.toPermHom G (Sylow 7 G)).ker := by
  let f := MulAction.toPermHom G (Sylow 7 G)
  let P : Sylow 7 G := default
  have hKH : f.ker ≤ normalizer (P : Set G) := by
    intro x hx
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun u : Perm (Sylow 7 G) => u P) (MonoidHom.mem_ker.mp hx)
  have hnot : ¬ 7 ∣ Nat.card f.ker :=
    not_dvd_card_sylow_action_ker_of_card_eq_prime hP
      (by rcases hs with h | h | h <;> rw [h] <;> decide)
  have hk240 : Nat.card f.ker ∣ 240 :=
    ((Nat.prime_seven.coprime_iff_not_dvd).mpr hnot).symm.dvd_of_dvd_mul_left
      (show Nat.card f.ker ∣ 7 * 240 from f.ker.card_subgroup_dvd_card.trans hdiv)
  have hdK := Subgroup.card_dvd_of_le hKH
  have hsmall : Nat.card f.ker ∣ 30 ∨ Nat.card f.ker ∣ 16 := by
    rcases hs with h | h | h
    · have hH := order1680_card_normalizer_dvd_of_sylow_seven_count P hdiv h
        (by decide) (by decide : 210 * 8 = 1680)
      exact Or.inl (show Nat.card f.ker ∣ Nat.gcd 240 210 from Nat.dvd_gcd hk240 (hdK.trans hH))
    · have hH := order1680_card_normalizer_dvd_of_sylow_seven_count P hdiv h
        (by decide) (by decide : 112 * 15 = 1680)
      exact Or.inr (show Nat.card f.ker ∣ Nat.gcd 240 112 from Nat.dvd_gcd hk240 (hdK.trans hH))
    · have hH := order1680_card_normalizer_dvd_of_sylow_seven_count P hdiv h
        (by decide) (by decide : 14 * 120 = 1680)
      exact Or.inr ((show Nat.card f.ker ∣ 2 from Nat.dvd_gcd hk240 (hdK.trans hH)).trans
        (by decide : 2 ∣ 16))
  have hcases : ∀ n ∈ (240 : ℕ).divisors, (n ∣ 30 ∨ n ∣ 16) →
      n.primeFactors.card ≤ 2 ∨ n = 30 := by decide +kernel
  rcases hcases _ (Nat.mem_divisors.mpr ⟨hk240, by decide⟩) hsmall with h | h
  · exact isSolvable_of_primeFactors_card_le_two (FiniteGrp.of f.ker) h
  · exact isSolvable_of_card_fifteen_or_thirty (Or.inr h)

private theorem order1680_sylow_seven_short_normalizer_bounds {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 7)] (P : Sylow 7 G) (hP : Nat.card P = 7)
    (hf : Function.Injective (MulAction.toPermHom G (Sylow 7 G))) :
    (Nat.card (Sylow 7 G) = 8 → Nat.card (normalizer (P : Set G)) ∣ 42) ∧
      (Nat.card (Sylow 7 G) = 15 → Nat.card (normalizer (P : Set G)) ∣ 588) := by
  classical
  let X := Sylow 7 G
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  let H := normalizer (P : Set G)
  let C := (P : Subgroup G).map f
  have hC : Nat.card C = 7 := (Subgroup.card_map_of_injective hf).trans hP
  have hHmap : Nat.card (H.map f) = Nat.card H := Subgroup.card_map_of_injective hf
  have hle : H.map f ≤ normalizer (C : Set (Perm X)) := Subgroup.le_normalizer_map f
  have hdH : Nat.card H ∣ Nat.card (normalizer (C : Set (Perm X))) :=
    hHmap ▸ Subgroup.card_dvd_of_le hle
  constructor
  · intro hs
    have hX : Fintype.card X = 8 := Nat.card_eq_fintype_card.symm.trans hs
    exact hdH.trans (card_normalizer_prime_perm_succ_dvd Nat.prime_seven hX C hC)
  · intro hs
    have hX : Fintype.card X = 15 := Nat.card_eq_fintype_card.symm.trans hs
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hP])
    have hz' : orderOf (z : G) = 7 := (Subgroup.orderOf_coe z).trans hz
    have hzP : zpowers (z : G) = (P : Subgroup G) := by
      apply eq_of_le_of_card_ge (zpowers_le.mpr z.property)
      rw [Nat.card_zpowers, hz', hP]
    have hfz : orderOf (f z) = 7 := (orderOf_injective f hf (z : G)).trans hz'
    have hCgen : C = zpowers (f z) :=
      (congrArg (Subgroup.map f) hzP.symm).trans (MonoidHom.map_zpowers f _)
    have hfix : Function.fixedPoints (f z) = {P} := by
      ext Q
      change (z : G) • Q = Q ↔ Q = P
      constructor
      · intro h
        have hle' : (P : Subgroup G) ≤ normalizer (Q : Set G) := by
          rw [← hzP]
          exact zpowers_le.mpr (Sylow.smul_eq_iff_mem_normalizer.mp h)
        have he := P.isPGroup'.inf_normalizer_sylow Q
        rw [inf_of_le_left hle'] at he
        exact Sylow.ext (P.is_maximal' Q.isPGroup' (he.le.trans inf_le_right))
      · rintro rfl
        exact Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer z.property)
    have hfixcard : Nat.card (Function.fixedPoints (f z)) = 1 := by rw [hfix]; simp
    have hsupport := support_card_fourteen_of_card_fixedPoints_one hX (f z) hfixcard
    exact hdH.trans (card_normalizer_two_seven_cycles_dvd hX C (f z) hCgen hfz hsupport)

private theorem order1680_radical_free_divisor_with_seven (G : FiniteGrp.{0})
    [Fact (Nat.Prime 7)] (hdiv : Nat.card G ∣ 1680) (h7 : 7 ∣ Nat.card G)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    Nat.card G = 168 ∨ Nat.card G = 336 ∨
      (Nat.card G = 1680 ∧ Nat.card (Sylow 7 G) = 120) := by
  classical
  obtain ⟨m, hm⟩ := h7
  have hmdiv : m ∣ 240 := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 7)
    rw [← hm]
    exact hdiv
  have hmn : ¬ 7 ∣ m := fun h => (by decide : ¬ 7 ∣ 240) (h.trans hmdiv)
  let P : Sylow 7 G := default
  have hP (Q : Sylow 7 G) : Nat.card Q = 7 ∧ Q.index = m :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := m) hm hmn
  have hdm : Nat.card (Sylow 7 G) ∣ m := (hP P).2 ▸ P.card_dvd_index
  have hd := hdm.trans hmdiv
  have hcases : ∀ d ∈ (240 : ℕ).divisors, d ≡ 1 [MOD 7] → d = 1 ∨ d = 8 ∨ d = 15 ∨ d = 120 := by
    decide +kernel
  have hc := hcases _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 7 G)
  have hs : Nat.card (Sylow 7 G) = 8 ∨ Nat.card (Sylow 7 G) = 15 ∨ Nat.card (Sylow 7 G) = 120 := by
    apply hc.resolve_left
    intro h1
    let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp h1.le
    exact false_of_normal_prime_of_order1680_radical_free hrad Nat.prime_seven
      ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  let f := MulAction.toPermHom G (Sylow 7 G)
  have hf : Function.Injective f := f.ker_eq_bot_iff.mp
    (hrad f.ker inferInstance (order1680_sylow_seven_kernel_solvable G hdiv (fun Q => (hP Q).1) hs))
  let H := normalizer (P : Set G)
  have hmul : Nat.card H * Nat.card (Sylow 7 G) = Nat.card G :=
    order1680_card_normalizer_mul_sylow_seven_card P
  have h7H : 7 ∣ Nat.card H := (hP P).1 ▸ Subgroup.card_dvd_of_le (show (P : Subgroup G) ≤ H from le_normalizer)
  have hbound := order1680_sylow_seven_short_normalizer_bounds P (hP P).1 hf
  rcases hs with h8 | h15 | h120
  · rw [h8] at hmul
    have hd336 : Nat.card G ∣ 336 := hmul ▸ Nat.mul_dvd_mul (hbound.1 h8) (dvd_rfl : 8 ∣ 8)
    have hd56 : 56 ∣ Nat.card G := hmul ▸ Nat.mul_dvd_mul h7H (dvd_rfl : 8 ∣ 8)
    have htest : ∀ n ∈ (336 : ℕ).divisors, 56 ∣ n →
        n.primeFactors.card ≤ 2 ∨ n = 168 ∨ n = 336 := by decide +kernel
    rcases htest _ (Nat.mem_divisors.mpr ⟨hd336, by decide⟩) hd56 with h | h | h
    · let : Group.IsSolvable G := isSolvable_of_primeFactors_card_le_two G h
      have ht := hrad (⊤ : Subgroup G) inferInstance inferInstance
      have he := congrArg (fun K : Subgroup G => Nat.card K) ht
      rw [Subgroup.card_top, Subgroup.card_bot] at he
      exact ((by decide : ¬ 56 ∣ 1) (he ▸ hd56)).elim
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hH112 := order1680_card_normalizer_dvd_of_sylow_seven_count P hdiv h15
      (by decide) (by decide : 112 * 15 = 1680)
    have hH28 : Nat.card H ∣ 28 :=
      (show Nat.card H ∣ Nat.gcd 112 588 from Nat.dvd_gcd hH112 (hbound.2 h15))
    rw [h15] at hmul
    have hd420 : Nat.card G ∣ 420 := hmul ▸ Nat.mul_dvd_mul hH28 (dvd_rfl : 15 ∣ 15)
    have hd105 : 105 ∣ Nat.card G := hmul ▸ Nat.mul_dvd_mul h7H (dvd_rfl : 15 ∣ 15)
    have htest : ∀ n ∈ (420 : ℕ).divisors, 105 ∣ n → n = 105 ∨ n = 210 ∨ n = 420 := by
      decide +kernel
    have hnormal : HasNormalPrime 7 G := by
      rcases htest _ (Nat.mem_divisors.mpr ⟨hd420, by decide⟩) hd105 with h | h | h
      · exact exists_normal_seven_of_card_one_hundred_five h
      · exact exists_normal_seven_of_card_two_hundred_ten h
      · exact exists_normal_seven_of_card_four_hundred_twenty h
    exact (false_of_normal_prime_of_order1680_radical_free hrad Nat.prime_seven hnormal).elim
  · rw [h120] at hmul
    have hd840 : 840 ∣ Nat.card G := hmul ▸ Nat.mul_dvd_mul h7H (dvd_rfl : 120 ∣ 120)
    have htest : ∀ n ∈ (1680 : ℕ).divisors, 840 ∣ n → n = 840 ∨ n = 1680 := by decide +kernel
    rcases htest _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) hd840 with h | h
    · rcases order840_normal_five_or_seven G h with h | h
      · exact (false_of_normal_prime_of_order1680_radical_free hrad Nat.prime_five h).elim
      · exact (false_of_normal_prime_of_order1680_radical_free hrad Nat.prime_seven h).elim
    · exact Or.inr (Or.inr ⟨h, h120⟩)

/-- A nontrivial radical-free group of order dividing 1680 is in one of the
four proper orders or has order 1680 and 120 Sylow seven subgroups. -/
theorem order1680_radical_free_divisor_cases (G : FiniteGrp.{0})
    [Fact (Nat.Prime 7)] (hdiv : Nat.card G ∣ 1680) (hpos : 1 < Nat.card G)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    Nat.card G = 60 ∨ Nat.card G = 120 ∨ Nat.card G = 168 ∨ Nat.card G = 336 ∨
      (Nat.card G = 1680 ∧ Nat.card (Sylow 7 G) = 120) := by
  by_cases h7 : 7 ∣ Nat.card G
  · exact Or.inr (Or.inr (order1680_radical_free_divisor_with_seven G hdiv h7 hrad))
  · have h240 : Nat.card G ∣ 240 :=
      ((Nat.prime_seven.coprime_iff_not_dvd).mpr h7).symm.dvd_of_dvd_mul_left
        (show Nat.card G ∣ 7 * 240 from hdiv)
    rcases order1680_card_eq_sixty_or_one_twenty_of_dvd_240 G h240 hpos hrad with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

end Erdos1160

/--
info: 'Erdos1160.order1680_radical_free_divisor_cases' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1680_radical_free_divisor_cases
