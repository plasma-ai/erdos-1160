module

public import Erdos1160.SimpleSylowDivisorSolvability
import all Erdos1160.Order1040SimpleSylow
import all Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1260SimpleDivisors
import all Erdos1160.Order2464And3432Solvable
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.FiniteChiefQuotientBounds
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts

/-!
# Solvability at orders 1400 and 2800

A centralizing involution would fix 22 of the 50 Sylow seven subgroups.
An involution inverting one of them could fix at most eight. All 22 fixed
subgroups would therefore be Sylow subgroups of its centralizer.
-/

@[expose] public section

open Equiv MulAction Subgroup Finset

namespace Erdos1160

private theorem simple_seven_fixed_false {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 1400 ∨ Nat.card G = 2800) (hns : ¬ Group.IsSolvable G) : False := by
  classical
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 7 G := default
  let d := Nat.card (Sylow 7 G)
  let N := normalizer (P : Set G)
  let C := centralizer (P : Set G)
  have hP (Q : Sylow 7 G) : Nat.card Q = 7 := by
    rcases hG with h | h <;> rw [Q.card_eq_multiplicity, h] <;> decide +kernel
  have hproper := sylow_ne_top_of_not_solvable hns P
  have hne : d ≠ 1 := order1040_sylow_count_ne_one P (hP P) hproper
  have hgt : 1 < d := by
    have hpos : 0 < d := Nat.card_pos
    omega
  have hmult : Nat.card N * d = Nat.card G := by
    rw [show d = N.index from P.card_eq_index_normalizer, card_mul_index]
  have hd : d ∣ 400 := by
    have hh : d ∣ Nat.card G / 7 := by
      rw [← hP P, ← P.toSubgroup.index_eq_card_div]
      exact P.card_dvd_index
    rcases hG with h | h <;> rw [h] at hh
    · exact hh.trans (by decide : 200 ∣ 400)
    · exact hh
  have hcases : ∀ i ∈ (400 : ℕ).divisors, 1 < i → i ≡ 1 [MOD 7] →
      i = 8 ∨ i = 50 ∨ i = 400 := by decide +kernel
  have h50 : d = 50 := by
    rcases hcases d (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hgt (card_sylow_modEq_one 7 G)
      with h | h | h
    · let f := MulAction.toPermHom G (Sylow 7 G)
      have hh := card_dvd_of_injective f (simple_sylow_action_injective hP hgt)
      rw [Nat.card_perm] at hh
      change Nat.card G ∣ d.factorial at hh
      rw [h] at hh
      rcases hG with hn | hn <;> rw [hn] at hh
      · exact ((by decide +kernel : ¬ 1400 ∣ (8 : ℕ).factorial) hh).elim
      · exact ((by decide +kernel : ¬ 2800 ∣ (8 : ℕ).factorial) hh).elim
    · exact h
    · have hN : Nat.card N = 7 := by
        rw [h] at hmult
        rcases hG with hn | hn <;> rw [hn] at hmult <;> omega
      exact (false_of_coprime_prime_sylow_normalizer hns P (hP P) (by
        change (Nat.card N).Coprime (7 - 1)
        rw [hN]; decide)).elim
  have hN : Nat.card N = 28 ∨ Nat.card N = 56 := by
    rw [h50] at hmult
    rcases hG with hn | hn <;> rw [hn] at hmult <;> omega
  let f := P.toSubgroup.normalizerMonoidHom
  let : IsCyclic P := isCyclic_of_prime_card (hP P)
  have hA : Nat.card (MulAut P) = 6 := by rw [IsCyclic.card_mulAut, hP P]; decide
  have hR : Nat.card f.range ∣ 6 := hA ▸ f.range.card_subgroup_dvd_card
  have hker : Nat.card f.ker = Nat.card C := by
    change Nat.card P.toSubgroup.normalizerMonoidHom.ker = Nat.card C
    rw [Subgroup.normalizerMonoidHom_ker]
    exact Nat.card_congr (subgroupOfEquivOfLe (centralizer_le_normalizer (P : Set G))).toEquiv
  have hprod := Subgroup.card_ker_mul_card_range f
  change Nat.card f.ker * Nat.card f.range = Nat.card N at hprod
  rw [hker] at hprod
  have heven : 2 ∣ Nat.card C := by
    have hh : ∀ i ∈ (6 : ℕ).divisors, i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 6 := by decide +kernel
    rcases hh _ (Nat.mem_divisors.mpr ⟨hR, by decide⟩) with h | h | h | h <;>
      rw [h] at hprod <;> rcases hN with hn | hn <;> omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := C) 2 heven
  let t : G := u
  have ht : orderOf t = 2 := (orderOf_coe u).trans hu
  have htP : t ∈ centralizer (P : Set G) := u.property
  have hsq : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  let k := Nat.card (fixedBy (Sylow 7 G) t)
  have hklt : k < d := order1040_simple_fixedBy_sylow_lt (fun he => by simp [he] at ht) hgt
  have h4 := simple_involution_card_fixedBy_modEq_four (X := Sylow 7 G) (G := G)
    (by rcases hG with hn | hn <;> omega) hsq
  have h7 := card_fixedBy_sylow_modEq_one_of_centralizes P (hP P) htP
  change k % 4 = d % 4 at h4
  change k % 7 = 1 % 7 at h7
  have hk : k = 22 := by omega
  have hall (Q : Sylow 7 G) (hQ : Q ∈ fixedBy (Sylow 7 G) t) : t ∈ centralizer (Q : Set G) := by
    apply (involution_centralizes_or_inverts_prime_subgroup (Q : Subgroup G) (hP Q) hsq
      (Sylow.smul_eq_iff_mem_normalizer.mp (mem_fixedBy.mp hQ))).resolve_right
    intro hi
    have hbound : k ≤ 1 + (d - 1) / 7 := card_fixedBy_sylow_le_of_inverts Q (hP Q) (by decide) hi
    omega
  have hdiv : k ∣ Nat.card G := card_fixedBy_dvd_card_of_centralizes P htP hall
  rcases hG with hn | hn <;> rw [hk, hn] at hdiv <;> omega

private def primeAtSevenDivisor (m : ℕ) : ℕ := if m = 700 then 5 else 7

private abbrev sevenDivisorCertificate (m : ℕ) : Prop :=
  let p := primeAtSevenDivisor m
  p ∈ m.primeFactors ∧
    ∀ d ∈ (m / p ^ m.factorization p).divisors, d ≡ 1 [MOD p] →
      d = 1 ∨ (d ≤ 32 ∧ ¬ m ∣ d.factorial) ∨ (m.factorization p = 1 ∧
        ((m / d).Coprime (p - 1) ∨ (d = p + 1 ∧ ¬ m / d ∣ p * (p - 1))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem order2800_divisor_cases : ∀ m ∈ (2800 : ℕ).divisors,
    m.primeFactors.card ≤ 2 ∨ m = 1400 ∨ m = 2800 ∨ sevenDivisorCertificate m := by
  decide +kernel

/-- Every group whose order divides 2800 is solvable. -/
theorem isSolvable_of_card_dvd_2800 (G : FiniteGrp.{0}) (hG : Nat.card G ∣ 2800) :
    Group.IsSolvable G := by
  refine isSolvable_of_simple_divisor_orders (n := Nat.card G) ?_ G rfl
  intro H hd hs
  let : IsSimpleGroup H := hs
  rcases order2800_divisor_cases _ (Nat.mem_divisors.mpr ⟨hd.trans hG, by decide⟩)
    with htwo | hA | hB | ⟨hp, hcert⟩
  · exact isSolvable_of_primeFactors_card_le_two H htwo
  · by_contra hns
    exact simple_seven_fixed_false (Or.inl hA) hns
  · by_contra hns
    exact simple_seven_fixed_false (Or.inr hB) hns
  · by_contra hns
    obtain ⟨d, hd, hmod, hgt, hfac, hprime⟩ := exists_simple_sylow_count hns rfl hp
    rcases hcert d hd hmod with h | ⟨_, h⟩ | ⟨he, hc | ⟨hs, hdiv⟩⟩
    · omega
    · exact h hfac
    · exact (hprime he).1 hc
    · exact hdiv ((hprime he).2 hs)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The chief-factor recurrence bounds the classes at order 2800. -/
theorem g_order2800_le : g 2800 ≤ 270064312619 :=
  (g_le_solvable_classes_of_cover (fun G hG => isSolvable_of_card_dvd_2800 G (hG ▸ dvd_refl _))).trans
    ((gWith_solvable_le_chief_count_table refinedChiefActionCount
      gWith_solvable_le_sum_refined_chief_factors 12 2800 (by decide) (by decide)).trans_eq
      (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.g_order2800_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order2800_le
