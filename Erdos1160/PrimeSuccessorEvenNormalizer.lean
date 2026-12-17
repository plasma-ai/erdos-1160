module

public import Erdos1160.RepeatedPrimeCycleNormalizer
import all Erdos1160.Order3960RadicalQuotients
import all Erdos1160.Order1260SimpleDivisors
import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

/-- On p+1 letters, the Sylow normalizer in a simple permutation group has
order dividing half the order of the affine group of the prime field. -/
theorem two_mul_card_normalizer_dvd_of_sylow_prime_successor
    {G : Type} [Group G] [Finite G] [IsSimpleGroup G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (hP : Nat.card P = p) (hc : Nat.card (Sylow p G) = p + 1)
    (hG : 2 < Nat.card G) :
    Nat.card (normalizer (P : Set G)) * 2 ∣ p * (p - 1) := by
  classical
  let X := Sylow p G
  let : Fintype X := Fintype.ofFinite X
  let f := MulAction.toPermHom G X
  let A := alternatingGroup X
  let C := P.toSubgroup.map f
  let N := normalizer (C : Set (Perm X))
  let H := normalizer (P : Set G)
  have hp : p.Prime := Fact.out
  have hf : Function.Injective f :=
    injective_sylow_action_of_simple (hc ▸ Nat.succ_lt_succ hp.pos)
  have hC : Nat.card C = p := (card_map_of_injective hf).trans hP
  have hA : C ≤ A := by
    rintro _ ⟨g, _, rfl⟩
    exact Perm.mem_alternatingGroup.mpr (sign_eq_one_of_simple_of_two_lt_card hG f g)
  have hpFact : p.factorial = p * (p - 1).factorial := by
    have he : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
    simpa only [he] using Nat.factorial_succ (p - 1)
  have hindex : ¬ p ∣ C.index := by
    rw [C.index_eq_card_div, Nat.card_perm, hc, hC, Nat.factorial_succ, hpFact,
      ← Nat.mul_assoc, Nat.mul_comm (p + 1) p, Nat.mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
    exact hp.not_dvd_mul (by simpa only [Nat.dvd_add_self_left] using hp.not_dvd_one)
      (fun hd => (Nat.not_le.mpr (Nat.sub_lt hp.pos (by decide))) (hp.dvd_factorial.mp hd))
  let U := (IsPGroup.of_card (p := p) (n := 1) (hC.trans (pow_one p).symm)).toSylow hindex
  have hsup : N ⊔ A = ⊤ := U.normalizer_sup_eq_top' hA
  have hnon : Nontrivial X :=
    Finite.one_lt_card_iff_nontrivial.mp (hc ▸ Nat.succ_lt_succ hp.pos)
  let : Nontrivial X := hnon
  have hnot : ¬ N ≤ A := by
    intro h
    rw [sup_of_le_right h] at hsup
    obtain ⟨x, hx⟩ := Perm.sign_surjective X (-1)
    have hxA : x ∈ A := hsup ▸ mem_top _
    have hone := Perm.mem_alternatingGroup.mp hxA
    rw [hx] at hone
    exact (by decide : (-1 : ℤˣ) ≠ 1) hone
  obtain ⟨x, hx, ha⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  let u := Perm.sign.comp N.subtype
  let y : N := ⟨x, hx⟩
  have hsy : u y ≠ 1 := fun h => ha (Perm.mem_alternatingGroup.mpr h)
  have htwo : 2 ≤ Nat.card u.range := Finite.one_lt_card_iff_nontrivial.mpr
    ⟨⟨⟨u y, ⟨y, rfl⟩⟩, 1, fun h => hsy (congrArg Subtype.val h)⟩⟩
  have hle : Nat.card u.range ≤ 2 := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_units_int] using u.range.card_le_card_group
  have hsub : H.map f ≤ N := Subgroup.le_normalizer_map f
  have hker : (H.map f).subgroupOf N ≤ u.ker := by
    intro z hz
    obtain ⟨g, _, hg⟩ := (show (z : Perm X) ∈ H.map f from hz)
    apply MonoidHom.mem_ker.mpr
    change Perm.sign (z : Perm X) = 1
    rw [← hg]
    exact sign_eq_one_of_simple_of_two_lt_card hG f g
  have hd := Subgroup.card_dvd_of_le hker
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hsub).toEquiv,
    Subgroup.card_map_of_injective hf] at hd
  have hfull : Nat.card N ∣ p * (p - 1) := card_normalizer_prime_perm_succ_dvd hp
    (Nat.card_eq_fintype_card.symm.trans hc) C hC
  rw [← Subgroup.card_ker_mul_card_range u, show Nat.card u.range = 2 by omega] at hfull
  exact (Nat.mul_dvd_mul hd (dvd_refl 2)).trans hfull

/-- A Sylow count forced to p+1 must satisfy the even affine normalizer bound. -/
theorem false_of_prime_successor_even_normalizer_test {n p q : ℕ} (hp : p.Prime)
    (hn : 2 < n) (hprod : n = p * q) (hpq : ¬ p ∣ q)
    (ht : ∀ r ∈ q.divisors, 1 < r → r ≡ 1 [MOD p] →
      ¬ (n / r).Coprime (p - 1) → r = p + 1)
    (hd : ¬ (n / (p + 1)) * 2 ∣ p * (p - 1))
    (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G) : False := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  let r := Nat.card (Sylow p G)
  let N := normalizer (P : Set G)
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := q)
    (by simpa using hG.trans hprod) hpq
  rw [pow_one] at hP
  have hdiv : r ∣ q := hi ▸ P.card_dvd_index
  have hpos : 0 < r := Nat.card_pos
  have hr : 1 < r := lt_of_le_of_ne (by omega) (Ne.symm (false_of_unique_prime_sylow hns P hP))
  have hN : Nat.card N = n / r := by
    have hh : Nat.card N * r = n := by
      rw [show r = N.index from P.card_eq_index_normalizer, card_mul_index, hG]
    rw [← hh, Nat.mul_div_cancel _ hpos]
  have he := ht r (Nat.mem_divisors.mpr ⟨hdiv, hi ▸ P.toSubgroup.index_ne_zero_of_finite⟩)
    hr (card_sylow_modEq_one p G)
    (fun h => false_of_coprime_prime_sylow_normalizer hns P hP (hN.symm ▸ h))
  apply hd
  rw [← he, ← hN]
  exact two_mul_card_normalizer_dvd_of_sylow_prime_successor P hP he (hG ▸ hn)

end Erdos1160
