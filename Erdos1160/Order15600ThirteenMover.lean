module

public import Erdos1160.Order9360SylowMover
import all Erdos1160.Order9360SylowMover
import all Erdos1160.Order3276And3672NormalPrimes
import all Erdos1160.SimplePrimeGenerationRank
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.SolvableNormalElementary
import Erdos1160.Order1040Solvable
import Mathlib.Data.Nat.Factorization.PrimePow

@[expose] public section

open Finset Subgroup Equiv Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

local instance moverPrimeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

private theorem normal_thirteen_small {n : ℕ} (G : FiniteGrp.{0}) (hg : Nat.card G = n)
    (hd : 13 ∣ n) (hs : ¬ 13 ∣ n / 13)
    (ht : ∀ r ∈ (n / 13).divisors, r ≡ 1 [MOD 13] → r = 1) : HasNormalPrime 13 G := by
  let P : Sylow 13 G := default
  obtain ⟨hc, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := n / 13)
    (hg.trans (Nat.mul_div_cancel' hd).symm) hs
  have hr := ht _ (Nat.mem_divisors.mpr ⟨hi ▸ P.card_dvd_index, hi ▸ P.toSubgroup.index_ne_zero_of_finite⟩)
    (card_sylow_modEq_one 13 G)
  let : Subsingleton (Sylow 13 G) := Finite.card_le_one_iff_subsingleton.mp hr.le
  exact ⟨P.toSubgroup, P.normal_of_subsingleton, hc⟩

private theorem order1040_normal_thirteen (G : FiniteGrp.{0}) (hg : Nat.card G = 1040) : HasNormalPrime 13 G := by
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hg]; decide)
  let : Group.IsSolvable G := order1040_isSolvable hg
  obtain ⟨K, p, r, hK, hp, hr, ⟨e⟩⟩ := exists_normal_elementary_abelian (G := G)
  let : K.Normal := hK
  have hk : Nat.card K = p ^ r := by
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have hpow : IsPrimePow (Nat.card K) := ⟨p, r, Nat.prime_iff.mp hp, hr, hk.symm⟩
  have ht : ∀ k ∈ socleFactoredDivisors 1040, k.primeFactors.card = 1 →
      k = 13 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16 ∨ k = 5 := by decide +kernel
  rcases ht _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hg ▸ K.card_subgroup_dvd_card, by decide⟩)
    (isPrimePow_iff_card_primeFactors_eq_one.mp hpow) with h | h | h | h | h | h
  · exact ⟨K, hK, h⟩
  · exact lift_normal_prime_of_quotient hg K h (by decide) (by decide +kernel) order520_has_normal_thirteen
  all_goals
    apply lift_normal_prime_of_quotient hg K h (by decide) (by decide +kernel)
    intro Q hQ
    exact normal_thirteen_small Q hQ (by decide) (by decide) (by decide +kernel)

private theorem proper_thirteen_normal_15600 (H : Type) [Group H] [Finite H]
    (hd : Nat.card H ∣ 15600) (hlt : Nat.card H < 15600) (hp : 13 ∣ Nat.card H)
    (h2 : 2 ∣ Nat.card H) (hf : 15600 ∣ (15600 / Nat.card H).factorial)
    (Q : Sylow 13 H) (hQ : Nat.card Q = 13) : Q.toSubgroup.Normal := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have htest : ∀ k ∈ socleFactoredDivisors 15600, k < 15600 → 13 ∣ k → 2 ∣ k →
      (15600 / k ≤ 32 → 15600 ∣ (15600 / k).factorial) → ∀ r ∈ socleFactoredDivisors (k / 13),
        r ≡ 1 [MOD 13] → r = 1 ∨ k = 520 ∨ k = 1040 := by decide +kernel
  have hi := Q.card_dvd_index
  rw [index_eq_card_div, hQ] at hi
  have hpos : Nat.card H / 13 ≠ 0 := by
    have := Nat.le_of_dvd Nat.card_pos hp
    omega
  rcases htest _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) hlt hp h2
      (fun _ => hf) _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hi, hpos⟩)
      (card_sylow_modEq_one 13 H) with hu | h
  · let : Subsingleton (Sylow 13 H) := Finite.card_le_one_iff_subsingleton.mp hu.le
    exact Q.normal_of_subsingleton
  have hn : HasNormalPrime 13 (FiniteGrp.of H) := h.elim (order520_has_normal_thirteen (FiniteGrp.of H)) (order1040_normal_thirteen (FiniteGrp.of H))
  obtain ⟨U, hU, hu⟩ := hn
  let : U.Normal := hU
  let V : Sylow 13 H := Sylow.ofCard U (hu.trans (hQ.symm.trans Q.card_eq_multiplicity))
  let : V.toSubgroup.Normal := inferInstanceAs U.Normal
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq H V Q
  have he : Q = V := hg.symm.trans Sylow.smul_eq_of_normal
  exact he ▸ (inferInstance : V.toSubgroup.Normal)

theorem prime_mover_15600 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 15600) (P : Sylow 13 G) :
    Nat.card P = 13 ∧ ∃ x : G, orderOf x = 2 ∧ x ∉ normalizer (P : Set G) ∧ P.toSubgroup ⊔ zpowers x = ⊤ := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hP : Nat.card P = 13 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1200) hG (by decide)).1
  let N := normalizer (P : Set G)
  have hproper : N ≠ ⊤ := by
    intro he
    let : P.toSubgroup.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with h | h
    · rw [show Nat.card P = Nat.card P.toSubgroup from rfl, h, card_bot] at hP
      contradiction
    · rw [show Nat.card P = Nat.card P.toSubgroup from rfl, h, card_top, hG] at hP
      contradiction
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG ▸ (by decide))
  obtain ⟨x, hx, hxN⟩ := prime_order_outside Nat.prime_two a ha N hproper
  refine ⟨hP, x, hx, hxN, ?_⟩
  let H := P.toSubgroup ⊔ zpowers x
  change H = ⊤
  by_contra he
  have hPH : P.toSubgroup ≤ H := le_sup_left
  have hxH : x ∈ H := (show zpowers x ≤ H from le_sup_right) (mem_zpowers x)
  have hc := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun h => he (top_le_iff.mp (h ▸ H.normalCore_le)))
  have hf := card_core_quotient_dvd_factorial H
  rw [← index_eq_card, hc, index_bot, hG, H.index_eq_card_div, hG] at hf
  have hlt := (card_lt_of_lt (lt_top_iff_ne_top.mpr he)).trans_eq (card_top.trans hG)
  let Q := P.subtype hPH
  have hQ : Nat.card Q = 13 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans hP
  have hh := proper_thirteen_normal_15600 H (hG ▸ H.card_subgroup_dvd_card) hlt (hP ▸ card_dvd_of_le hPH)
    (hx ▸ H.orderOf_dvd_natCard hxH) hf Q hQ
  exact hxN ((normal_subgroupOf_iff_le_normalizer hPH).mp hh hxH)

end Erdos1160.SeedFourteen
