module

public import Erdos1160.PowerMonotone

import Erdos1160.BinaryOddSylowAut
import Erdos1160.CoprimeSylowAutomorphismProduct
import all Erdos1160.FiniteRangeTransferSieve
import Erdos1160.HigmanClassTwoEffective
import Erdos1160.PrimeTransferSplitCount
import all Erdos1160.SeedFourteenPrimeTransferEnvelope

/-!
# Prime transfer with a cofactor below 8192

An odd Sylow subgroup of a group of order below 8192 has rank at most eight.
For a Sylow two-subgroup we use the quadratic bound on the odd part of its
automorphisms at a single prime. Together these bounds control all the split
actions at once, without a table of linear group orders.
-/

@[expose] public section

namespace Erdos1160

/-- Every possible nontrivial Sylow count forces the normalizer of a subgroup
of order `p` to centralize it. -/
def SmallCofactorTransfer (n : ℕ) : Prop :=
  ∃ p q : ℕ, n = p * q ∧ p.Prime ∧ p ≠ 2 ∧ p.Coprime q ∧ q < 8192 ∧
    ∀ d, d ∣ q → d ≡ 1 [MOD p] → d = 1 ∨ (p * (q / d)).Coprime (p - 1)

private theorem aut_bound {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (N : FiniteGrp.{0}) (hc : ¬ p ∣ Nat.card N) (hn : Nat.card N < 8192)
    (S : Sylow p (MulAut N)) : Nat.card S ≤ Nat.card N ^ 8 := by
  have h := card_sylow_mulAut_le_prod_of_not_dvd_card hc S
    (fun r => (r ^ (Nat.card N).factorization r) ^ 8) (by
      intro r hr P T
      have hpr := Nat.prime_of_mem_primeFactors hr
      let : Fact r.Prime := ⟨hpr⟩
      have he := P.card_eq_multiplicity
      rw [← he]
      by_cases h₂ : r = 2
      · subst r
        refine (card_sylow_odd_prime_mulAut_le_four_pow hp he T).trans ?_
        rw [he, show 4 = 2 ^ 2 by decide, ← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have hsmall : (Nat.card N).factorization r ≤ 8 := by
        by_contra! h
        have h₃ : 3 ≤ r := by
          have := hpr.two_le
          omega
        have hh : 3 ^ 9 ≤ Nat.card N := calc
          _ ≤ r ^ (Nat.card N).factorization r :=
            (Nat.pow_le_pow_left h₃ 9).trans (Nat.pow_le_pow_right hpr.pos h)
          _ = Nat.card P := he.symm
          _ ≤ Nat.card N := Nat.card_le_card_of_injective P.toSubgroup.subtype
            P.toSubgroup.subtype_injective
        omega
      have hrank := (rank_le_of_card_prime_pow P hpr he).trans hsmall
      have ht : Nat.card T ≤ Nat.card (MulAut P) :=
        Nat.card_le_card_of_injective T.toSubgroup.subtype T.toSubgroup.subtype_injective
      exact ht.trans ((card_mulAut_le_card_pow_rank P).trans
        (Nat.pow_le_pow_right Nat.card_pos hrank)))
  rw [Finset.prod_pow, ← Nat.prod_primeFactors_pow_factorization Nat.card_pos.ne'] at h
  exact h

/-- The same bound works for all odd primes. At cofactor 4096 we use the
sharper estimate for a two-group directly. -/
theorem pointwise_of_small_cofactor_transfer {n m : ℕ} (hn : 0 < n) (hm : 16 ≤ m)
    (h : SmallCofactorTransfer n) : g n < g (2 ^ m) := by
  obtain ⟨p, q, rfl, hp, hp₂, hc, hq, hd⟩ := h
  have hpos : 0 < q := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
  let : Fact p.Prime := ⟨hp⟩
  have hctrl (d : Fin (q + 1)) := hd d.val
  have hbound := FiniteRange.preceding_le hpos hq
  refine lt_of_lt_of_le ?_ ((Higman.higmanLowerBoundEval_le 16).trans (g_pow_mono hm))
  by_cases he : q = 4096
  · subst q
    have h := g_prime_mul_le_of_sylow_transfer_aut_bound hp hpos hc hctrl
      (by decide : 0 < 4 ^ 12) (fun N hN S =>
        card_sylow_odd_prime_mulAut_le_four_pow hp₂ (show Nat.card N = 2 ^ 12 from hN) S)
    exact lt_of_le_of_lt (h.trans (Nat.mul_le_mul_left _ hbound)) (by decide +kernel)
  have h := g_prime_mul_le_of_sylow_transfer_aut_bound hp hpos hc hctrl
    (pow_pos hpos 8) (fun N hN S => by
      rw [← hN]
      exact aut_bound hp₂ N (by rw [hN]; exact hp.coprime_iff_not_dvd.mp hc)
        (by rw [hN]; exact hq) S)
  have hcap : g q ≤ 9626303488618167820631083502 := by
    refine hbound.trans ?_
    rw [FiniteRange.precedingCap, ite_eq_right he, SeedFourteen.precedingCofactorCap]
    split_ifs <;> decide
  have hle : q ≤ 8191 := by omega
  exact lt_of_le_of_lt (h.trans (Nat.mul_le_mul
    (Nat.add_le_add hle (Nat.pow_le_pow_left hle 8)) hcap)) (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.pointwise_of_small_cofactor_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.pointwise_of_small_cofactor_transfer
