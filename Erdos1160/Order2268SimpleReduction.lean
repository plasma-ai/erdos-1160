module

public import Erdos1160.SimpleSylowDivisorSolvability
import Erdos1160.OrderSevenHundredFiftySix
import Erdos1160.FiniteOddNonsolvableCounts
import all Erdos1160.CumulativeElevenSolvableChiefFactorCounts

/-!
# The nonsolvable part of the order-2268 count
-/

@[expose] public section

open Finset

namespace Erdos1160

private abbrev sevenCertificate (n : ℕ) : Prop :=
  7 ∈ n.primeFactors ∧
  ∀ d ∈ (n / 7 ^ n.factorization 7).divisors, d ≡ 1 [MOD 7] →
    d = 1 ∨ (d ≤ 16 ∧ ¬ n ∣ d.factorial) ∨
      (n.factorization 7 = 1 ∧ ((n / d).Coprime 6 ∨ (d = 8 ∧ ¬ n / d ∣ 42)))

set_option maxRecDepth 8192 in
private theorem proper_divisor_cases : ∀ n ∈ (2268 : ℕ).divisors, n < 2268 →
    n.primeFactors.card ≤ 2 ∨ n = 756 ∨ sevenCertificate n := by decide +kernel

/-- Proper divisor orders of 2268 admit only solvable groups. -/
theorem order2268_proper_divisor_solvable (H : FiniteGrp.{0})
    (hd : Nat.card H ∣ 2268) (hlt : Nat.card H < 2268) : Group.IsSolvable H := by
  refine isSolvable_of_simple_divisor_orders (n := Nat.card H) ?_ H rfl
  intro K hk hsimple
  let : IsSimpleGroup K := hsimple
  have hKlt := (Nat.le_of_dvd Nat.card_pos hk).trans_lt hlt
  rcases proper_divisor_cases _ (Nat.mem_divisors.mpr ⟨hk.trans hd, by decide⟩) hKlt
    with htwo | he | ⟨hp, cert⟩
  · exact isSolvable_of_primeFactors_card_le_two K htwo
  · exact (order756_not_simple he hsimple).elim
  · by_contra hn
    obtain ⟨d, hd, hm, hgt, hfac, hprime⟩ := exists_simple_sylow_count hn rfl hp
    rcases cert d hd hm with h | ⟨_, h⟩ | ⟨hv, hc | ⟨hs, hb⟩⟩
    · omega
    · exact h hfac
    · exact (hprime hv).1 hc
    · exact hb ((hprime hv).2 hs)

/-- Every nonsolvable group at order 2268 is simple. -/
theorem order2268_simple_of_nonsolvable (G : FiniteGrp.{0}) (hG : Nat.card G = 2268)
    (hn : ¬ Group.IsSolvable G) : IsSimpleGroup G := by
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp (by rw [hG]; decide)
  constructor
  intro N hNormal
  let : N.Normal := hNormal
  by_cases hb : N = ⊥
  · exact Or.inl hb
  by_cases ht : N = ⊤
  · exact Or.inr ht
  exfalso
  have hNlt : Nat.card N < Nat.card G := by
    rw [← N.card_mul_index]
    exact (lt_mul_iff_one_lt_right Nat.card_pos).mpr (Subgroup.one_lt_index_of_ne_top ht)
  have hQlt : Nat.card (G ⧸ N) < Nat.card G := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N]
    exact (lt_mul_iff_one_lt_right Nat.card_pos).mpr (N.one_lt_card_iff_ne_bot.mpr hb)
  let : Group.IsSolvable N := order2268_proper_divisor_solvable (FiniteGrp.of N)
    (hG ▸ N.card_subgroup_dvd_card) (hG ▸ hNlt)
  let : Group.IsSolvable (G ⧸ N) := order2268_proper_divisor_solvable (FiniteGrp.of (G ⧸ N))
    (hG ▸ ⟨Nat.card N, Subgroup.card_eq_card_quotient_mul_card_subgroup N⟩) (hG ▸ hQlt)
  exact hn (Group.isSolvable_of_subgroup_quotient N)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- A bound on the simple classes of order 2268 suffices for the full count. -/
theorem order2268_le_of_simple_count {B : ℕ} (h : gWith (fun G => IsSimpleGroup G) 2268 ≤ B) :
    g 2268 ≤ 95154519138 + B := by
  rw [g_eq_solvable_add_nonsolvable]
  apply Nat.add_le_add
  · exact (gWith_solvable_le_chief_count_table refinedChiefActionCount
      gWith_solvable_le_sum_refined_chief_factors 12 2268 (by decide) (by decide)).trans_eq
      (by decide +kernel)
  · refine le_trans ?_ h
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    rintro _ ⟨G, ⟨hG, hns⟩, rfl⟩
    exact ⟨G, ⟨hG, order2268_simple_of_nonsolvable G hG hns⟩, rfl⟩

end Erdos1160

/-- info: 'Erdos1160.order2268_le_of_simple_count' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order2268_le_of_simple_count
