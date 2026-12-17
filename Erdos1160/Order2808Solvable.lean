module

public import Erdos1160.SimpleSylowDivisorSolvability
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.EvenInvolutionFixedPoints
import Erdos1160.Order1404Faithful
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1260SimpleDivisors
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Solvability for divisors of 2808

A centralizing involution in a simple group of order 2808 would fix fewer
than 27 Sylow thirteen subgroups. Its fixed count must be 1 modulo 13
and 3 modulo 4.
-/

@[expose] public section

open Equiv Subgroup MulAction

namespace Erdos1160

private theorem false_of_simple_order1404 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 1404) : False := by
  have proper (N : Subgroup G) (hn : N.Normal) {a : ℕ} (ha : Nat.card N = a)
      (hl : 1 < a) (hu : a < 1404) : False := by
    let : N.Normal := hn
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N with hb | ht
    · rw [hb, Subgroup.card_bot] at ha
      omega
    · rw [ht, Subgroup.card_top, hG] at ha
      omega
  rcases order1404_sylow_cases G hG with ⟨N, hn, ha⟩ | ⟨N, hn, ha⟩ | ⟨N, hn, ha⟩ | hf
  · exact proper N hn ha (by decide) (by decide)
  · exact proper N hn ha (by decide) (by decide)
  · exact proper N hn ha (by decide) (by decide)
  · obtain ⟨N, hn, ha⟩ := order1404_normal_odd_hall_of_faithful_action G hG hf
    exact proper N hn ha (by decide) (by decide)

private theorem false_of_nonsolvable_simple_order2808 (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 2808) (hns : ¬ Group.IsSolvable G) : False := by
  classical
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 13 G := default
  have hs (Q : Sylow 13 G) : Nat.card Q = 13 ∧ Q.index = 216 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 216) hG (by decide)
  have hd : Nat.card (Sylow 13 G) ∣ 216 := (hs P).2 ▸ P.card_dvd_index
  have htest : ∀ d ∈ (216 : ℕ).divisors, d ≡ 1 [MOD 13] → d = 1 ∨ d = 27 := by decide +kernel
  have hc : Nat.card (Sylow 13 G) = 27 :=
    (htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 13 G)).resolve_left
      (false_of_unique_prime_sylow hns P (hs P).1)
  let N := normalizer (P : Set G)
  have hN : Nat.card N = 104 := by
    have h := N.card_mul_index
    change Nat.card N * (normalizer (P : Set G)).index = _ at h
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    omega
  let χ := (P : Subgroup G).normalizerMonoidHom
  let : IsCyclic P := isCyclic_of_prime_card (hs P).1
  have hAut : Nat.card (MulAut P) = 12 := by rw [IsCyclic.card_mulAut, (hs P).1]; decide
  have h₁₂ : Nat.card χ.range ∣ 12 := hAut ▸ χ.range.card_subgroup_dvd_card
  have h₁₀₄ : Nat.card χ.range ∣ 104 := hN ▸ Subgroup.card_range_dvd χ
  have h₄ : Nat.card χ.range ∣ 4 := by
    exact (Nat.dvd_gcd h₁₂ h₁₀₄).trans (by decide : Nat.gcd 12 104 ∣ 4)
  have hprod := Subgroup.card_ker_mul_card_range χ
  change Nat.card χ.ker * Nat.card χ.range = Nat.card N at hprod
  rw [hN] at hprod
  have hcases : ∀ k ∈ (4 : ℕ).divisors, k = 1 ∨ k = 2 ∨ k = 4 := by decide +kernel
  have heven : 2 ∣ Nat.card χ.ker := by
    rcases hcases _ (Nat.mem_divisors.mpr ⟨h₄, by decide⟩) with h | h | h <;> rw [h] at hprod <;> omega
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := χ.ker) 2 heven
  let x : G := (y.val : N)
  have hx : orderOf x = 2 := (Subgroup.orderOf_coe (y.val : N)).trans ((Subgroup.orderOf_coe y).trans hy)
  have hcentralizes (z : N) (hz : z ∈ χ.ker) : (z : G) ∈ centralizer (P : Set G) := by
    change z ∈ (P : Subgroup G).normalizerMonoidHom.ker at hz
    rw [Subgroup.normalizerMonoidHom_ker] at hz
    exact hz
  have hxC : x ∈ centralizer (P : Set G) := hcentralizes y.val y.property
  let X := Sylow 13 G
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  have hne : x ≠ 1 := by intro he; simp [he] at hx
  have hlt : Nat.card (fixedBy X x) < 27 := by
    rw [← hc]
    exact order1040_simple_fixedBy_sylow_lt (p := 13) hne (by rw [hc]; decide)
  have h13 := card_fixedBy_sylow_modEq_one_of_centralizes P (hs P).1 hxC
  have hxpow : x ^ 2 = 1 := hx ▸ pow_orderOf_eq_one x
  have hsq : (f x) ^ 2 = 1 := by rw [← map_pow, hxpow, map_one]
  have hsign := sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide) f x
  have h4 : Nat.card (fixedBy X x) ≡ Nat.card X [MOD 4] := by
    change Nat.card (Function.fixedPoints (f x)) ≡ Nat.card X [MOD 4]
    simpa only [Nat.card_eq_fintype_card] using card_fixedPoints_modEq_four_of_sign_eq_one (f x) hsq hsign
  change Nat.card (fixedBy X x) % 13 = 1 % 13 at h13
  change Nat.card (fixedBy X x) % 4 = Nat.card X % 4 at h4
  rw [hc] at h4
  have hbad : ∀ k : Fin 27, k.val % 13 = 1 → k.val % 4 = 27 % 4 → False := by decide +kernel
  exact hbad ⟨_, hlt⟩ h13 h4

/-- Every finite group whose order divides 2808 is solvable. -/
theorem isSolvable_of_card_dvd_order2808 (G : FiniteGrp.{0}) (hG : Nat.card G ∣ 2808) : Group.IsSolvable G := by
  refine isSolvable_of_simple_divisor_orders (n := Nat.card G) ?_ G rfl
  intro H hH hsimple
  let : IsSimpleGroup H := hsimple
  by_contra hns
  have hcert : ∀ n ∈ (2808 : ℕ).divisors, n.primeFactors.card ≤ 2 ∨ n = 702 ∨ n = 1404 ∨ n = 2808 ∨
      (13 ∈ n.primeFactors ∧ ∀ j ∈ (n / 13 ^ n.factorization 13).divisors, j ≡ 1 [MOD 13] → j = 1) := by
    decide +kernel
  rcases hcert _ (Nat.mem_divisors.mpr ⟨hH.trans hG, by decide⟩) with hs | h | h | h | ⟨hp, h⟩
  · exact hns (isSolvable_of_primeFactors_card_le_two H hs)
  · exact false_of_exactly_one_factor_two hns (m := 351) (by omega) (by decide)
  · exact false_of_simple_order1404 H h
  · exact false_of_nonsolvable_simple_order2808 H h hns
  · obtain ⟨j, hj, hm, hgt, _⟩ := exists_simple_sylow_count hns rfl hp
    exact (Nat.ne_of_gt hgt) (h j hj hm)

/-- The nonsolvable subtotal at 2808 is zero. -/
theorem gWith_order2808_nonsolvable_eq_zero : gWith (fun G => ¬ Group.IsSolvable G) 2808 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 2808 ∧ ¬ Group.IsSolvable G} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro G ⟨hG, hns⟩
    exact hns (isSolvable_of_card_dvd_order2808 G (hG.symm ▸ dvd_rfl))
  simp [gWith, he]

end Erdos1160

/-- info: 'Erdos1160.gWith_order2808_nonsolvable_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order2808_nonsolvable_eq_zero
