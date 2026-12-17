module

public import Erdos1160.PrimePowerOneGeneratorCount
public import Erdos1160.OddLeastPrimeTransfer
public import Erdos1160.FiveSquareSharedIndex
public import Erdos1160.SylowSubgroupInventory
import all Erdos1160.SimplePrimeGenerationRank

@[expose] public section

open Subgroup Equiv Finset

namespace Erdos1160.SeedFourteen

private theorem normal_sylow_of_unique_count {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) (h : Nat.card (Sylow p G) = 1) : P.toSubgroup.Normal := by
  let : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp h.le
  exact P.normal_of_subsingleton

/-- The unique Sylow subgroup of a normal Hall complement is normal in the whole group. -/
private theorem normal_sylow_of_least_complement {G : Type*} [Group G] [Finite G]
    {p k m : ℕ} [Fact p.Prime] (P : Sylow p G) (hP : Nat.card P = p ^ 2)
    (hG : Nat.card G = 3 ^ 1 * m) (h3 : ¬ 3 ∣ m) (hmin : (3 ^ 1 * m).minFac = 3)
    (hodd : Odd (3 ^ 1 * m)) (hm : m = p ^ 2 * k) (hpk : ¬ p ∣ k)
    (ht : ∀ d ∈ k.divisors, d ≡ 1 [MOD p] → d = 1) : P.toSubgroup.Normal := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let T : Sylow 3 G := default
  obtain ⟨hT, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul T hG h3
  obtain ⟨f, hc, _⟩ := exists_least_prime_sylow_normal_complement T (hG ▸ hmin)
    (hG ▸ hodd) (Or.inl (by simpa using hT))
  let K := f.ker
  have hK : Nat.card K = m := hc.index_eq_card.symm.trans hi
  let U : Sylow p K := default
  obtain ⟨hU, hiU⟩ := sylow_card_index_of_card_eq_prime_pow_mul U (hK.trans hm) hpk
  have hu := ht _ (Nat.mem_divisors.mpr ⟨hiU ▸ U.card_dvd_index,
    hiU ▸ U.toSubgroup.index_ne_zero_of_finite⟩) (card_sylow_modEq_one p K)
  let : Subsingleton (Sylow p K) := Finite.card_le_one_iff_subsingleton.mp hu.le
  let H := U.toSubgroup.map K.subtype
  let : H.Normal := inferInstanceAs (U.toSubgroup.map f.ker.subtype).Normal
  have hH : Nat.card H = Nat.card P := (card_map_of_injective K.subtype_injective).trans (hU.trans hP.symm)
  let V : Sylow p G := Sylow.ofCard H (hH.trans P.card_eq_multiplicity)
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G V P
  let : V.toSubgroup.Normal := inferInstanceAs H.Normal
  have he : P = V := hg.symm.trans Sylow.smul_eq_of_normal
  exact he ▸ (inferInstance : V.toSubgroup.Normal)

theorem exists_square_sylow_mover {n p q m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : n = p ^ 2 * m) (hm : ¬ p ∣ m) (hgt : p ^ 2 < n) (hqn : q ∣ n)
    (hlocal : ∀ (H : Type) [Group H] [Finite H], Nat.card H ∣ n → Nat.card H < n →
      p ^ 2 ∣ Nat.card H → q ∣ Nat.card H → n ∣ (n / Nat.card H).factorial →
      ∀ Q : Sylow p H, Nat.card Q = p ^ 2 → Q.toSubgroup.Normal)
    (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = n) (P : Sylow p G) :
    Nat.card P = p ^ 2 ∧ ∃ x : G, orderOf x = q ∧ P.toSubgroup ⊔ zpowers x = ⊤ := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have hP := (sylow_card_index_of_card_eq_prime_pow_mul P (hG.trans hn) hm).1
  let N := normalizer (P : Set G)
  have hproper : N ≠ ⊤ := by
    intro he
    let : P.toSubgroup.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with hb | ht
    · have hh := hP
      rw [show Nat.card P = Nat.card P.toSubgroup from rfl, hb, card_bot] at hh
      exact (Nat.one_lt_pow (by decide : 2 ≠ 0) hp.one_lt).ne hh
    · rw [show Nat.card P = Nat.card P.toSubgroup from rfl, ht, card_top, hG] at hP
      omega
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := G) q (hG ▸ hqn)
  obtain ⟨x, hx, hxN⟩ := prime_order_outside hq a ha N hproper
  refine ⟨hP, x, hx, ?_⟩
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
  have hQ : Nat.card Q = p ^ 2 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans hP
  have hh := hlocal H (hG ▸ H.card_subgroup_dvd_card) hlt (hP ▸ card_dvd_of_le hPH)
    (hx ▸ H.orderOf_dvd_natCard hxH) hf Q hQ
  exact hxN ((normal_subgroupOf_iff_le_normalizer hPH).mp hh hxH)

end Erdos1160.SeedFourteen
