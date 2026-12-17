module

public import Erdos1160.SimpleSylowDivisorSolvability
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.Order264SharpFor792
import Erdos1160.OrderFiveHundredSixty
import Erdos1160.OrderOneThousandOneHundredFour

/-!
# Solvability at divisor orders in the exponent-twelve interval

The Sylow count and permutation normalizer conditions exclude every
nonsolvable simple divisor except for four orders. At each exception a
previously counted normal subgroup is nontrivial and proper.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

/-- Nine residual orders whose simple divisor orders are solvable. -/
def cumulativeTwelveSimpleDivisorOrders : Finset ℕ := [2112, 2208, 2240, 2376, 2904, 2912, 3312, 3640, 3920].toFinset

private def witnessPrime (m : ℕ) : ℕ :=
  match m with
  | 70 | 140 | 280 | 364 | 490 | 728 | 980 | 1120 | 1960 | 2240 | 3920 => 7
  | 66 | 132 | 198 | 396 | 528 | 594 | 726 | 1056 | 1188 | 1452 | 2112 | 2376 | 2904 => 11
  | 130 | 182 | 260 | 455 | 520 | 910 | 1456 | 1820 | 2912 | 3640 => 13
  | 138 | 276 | 414 | 552 | 828 | 1656 | 2208 | 3312 => 23
  | _ => 0

private abbrev divisorCertificate (m : ℕ) : Prop :=
  let p := witnessPrime m
  p ∈ m.primeFactors ∧
    ∀ d ∈ (m / p ^ m.factorization p).divisors, d ≡ 1 [MOD p] →
      (d = 1 ∨ (d ≤ 32 ∧ ¬ m ∣ d.factorial) ∨ (m.factorization p = 1 ∧
        ((m / d).Coprime (p - 1) ∨ (d = p + 1 ∧ ¬ m / d ∣ p * (p - 1)))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem divisor_cases : ∀ n ∈ cumulativeTwelveSimpleDivisorOrders, ∀ m ∈ n.divisors,
    m.primeFactors.card ≤ 2 ∨ m ∈ ({264, 560, 792, 1104} : Finset ℕ) ∨ divisorCertificate m := by
  decide +kernel

private theorem false_of_proper_normal_size {G : FiniteGrp.{0}} [IsSimpleGroup G]
    {k : ℕ} (h : HasNormalPrime k G) (h1 : k ≠ 1) (hG : k ≠ Nat.card G) : False := by
  obtain ⟨K, hn, hc⟩ := h
  let : K.Normal := hn
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with hb | ht
  · exact h1 (hc.symm.trans (hb ▸ card_bot))
  · exact hG (hc.symm.trans (ht ▸ card_top))

private theorem false_of_exceptional_order (G : FiniteGrp.{0}) [IsSimpleGroup G]
    {m : ℕ} (hG : Nat.card G = m) (hm : m ∈ ({264, 560, 792, 1104} : Finset ℕ)) : False := by
  simp only [mem_insert, mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact false_of_proper_normal_size (order_two_hundred_sixty_four_has_normal_eleven G hG)
      (by decide) (by rw [hG]; decide)
  · rcases order560_normal_five_or_seven hG with h | h
    · exact false_of_proper_normal_size (k := 5) h (by decide) (by rw [hG]; decide)
    · exact false_of_proper_normal_size (k := 7) h (by decide) (by rw [hG]; decide)
  · rcases order792_normal_eleven_or_three G hG with h | h
    · exact false_of_proper_normal_size h (by decide) (by rw [hG]; decide)
    · exact false_of_proper_normal_size h (by decide) (by rw [hG]; decide)
  · exact false_of_proper_normal_size (k := 23) (order1104_has_normal_twenty_three hG)
      (by decide) (by rw [hG]; decide)

/-- Groups at the nine listed orders and their divisor orders are solvable. -/
theorem isSolvable_of_dvd_cumulativeTwelveSimpleDivisorOrder {n : ℕ}
    (hn : n ∈ cumulativeTwelveSimpleDivisorOrders) (G : FiniteGrp.{0}) (hG : Nat.card G ∣ n) :
    Group.IsSolvable G := by
  refine isSolvable_of_simple_divisor_orders (n := Nat.card G) ?_ G rfl
  intro H hH hsimple
  let : IsSimpleGroup H := hsimple
  have hpos : ∀ i ∈ cumulativeTwelveSimpleDivisorOrders, 0 < i := by decide +kernel
  rcases divisor_cases n hn _ (Nat.mem_divisors.mpr ⟨hH.trans hG, (hpos n hn).ne'⟩)
    with htwo | hexc | ⟨hp, hcert⟩
  · exact isSolvable_of_primeFactors_card_le_two H htwo
  · exact (false_of_exceptional_order H rfl hexc).elim
  · by_contra hns
    obtain ⟨d, hd, hmod, hgt, hfac, hprime⟩ := exists_simple_sylow_count hns rfl hp
    rcases hcert d hd hmod with h | ⟨_, h⟩ | ⟨he, hc | ⟨hs, hdiv⟩⟩
    · omega
    · exact h hfac
    · exact (hprime he).1 hc
    · exact hdiv ((hprime he).2 hs)

end Erdos1160

/--
info: 'Erdos1160.isSolvable_of_dvd_cumulativeTwelveSimpleDivisorOrder' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isSolvable_of_dvd_cumulativeTwelveSimpleDivisorOrder
