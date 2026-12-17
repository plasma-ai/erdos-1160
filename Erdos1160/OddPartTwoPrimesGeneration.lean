module

public import Erdos1160.SylowCore

import Erdos1160.External.Burnside.Burnside
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Tactic.Ring

/-!
# Generating nonsolvable groups whose odd part is a prime times a prime power
-/

@[expose] public section

namespace Erdos1160

/-- In a nonsolvable group of order `2 ^ u * (r * p ^ v)` with odd primes
`r < p`, the Sylow two and Sylow `p` subgroups generate the whole group. -/
theorem sylow_prime_sup_sylow_two_eq_top_of_nonsolvable_prime_times_prime_power
    {Q : Type*} [Group Q] [Finite Q] {u r p v : ℕ}
    [Fact (Nat.Prime 2)] [Fact r.Prime] [Fact p.Prime]
    (hr2 : r ≠ 2) (hrp : r < p)
    (hQ : Nat.card Q = 2 ^ u * (r * p ^ v)) (hn : ¬ Group.IsSolvable Q)
    (P : Sylow 2 Q) (D : Sylow p Q) :
    (D : Subgroup Q) ⊔ (P : Subgroup Q) = ⊤ := by
  let H := (D : Subgroup Q) ⊔ (P : Subgroup Q)
  have hr : r.Prime := Fact.out
  have hp : p.Prime := Fact.out
  have hrtwo := hr.two_le
  have hp2 : p ≠ 2 := by omega
  have hodd : Odd (r * p ^ v) :=
    (hr.odd_of_ne_two hr2).mul (hp.odd_of_ne_two hp2).pow
  have hnd2 : ¬ p ∣ 2 ^ u := fun hd =>
    hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one)
  have hndr : ¬ p ∣ r := fun hd =>
    hrp.ne' (((Nat.dvd_prime hr).mp hd).resolve_left hp.ne_one)
  have hnd : ¬ p ∣ 2 ^ u * r := fun hd => (hp.dvd_mul.mp hd).elim hnd2 hndr
  have hP := (sylow_card_index_of_card_eq_prime_pow_mul P hQ hodd.not_two_dvd_nat).2
  have hQ' : Nat.card Q = p ^ v * (2 ^ u * r) := by rw [hQ]; ring
  have hD := (sylow_card_index_of_card_eq_prime_pow_mul D hQ' hnd).2
  have hoddIndex : H.index ∣ r * p ^ v :=
    hP ▸ Subgroup.index_dvd_of_le (show (P : Subgroup Q) ≤ H from le_sup_right)
  have hbinaryIndex : H.index ∣ 2 ^ u * r :=
    hD ▸ Subgroup.index_dvd_of_le (show (D : Subgroup Q) ≤ H from le_sup_left)
  have hcop : H.index.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr (fun hd => hnd (hd.trans hbinaryIndex))).symm
  have hindex : H.index ∣ r := (hcop.pow_right v).dvd_of_dvd_mul_right hoddIndex
  rcases (Nat.dvd_prime hr).mp hindex with h1 | hR
  · exact Subgroup.index_eq_one.mp h1
  · exfalso
    apply hn
    have hH : Nat.card H = 2 ^ u * p ^ v := by
      apply Nat.eq_of_mul_eq_mul_right (m := r) hr.pos
      calc
        _ = 2 ^ u * (r * p ^ v) := by simpa only [hR, hQ] using H.card_mul_index
        _ = _ := by ring
    let : Group.IsSolvable H := burnside_solvable hH
    let : Group.IsSolvable H.normalCore :=
      Group.isSolvable_of_isSolvable_injective (f := Subgroup.inclusion H.normalCore_le)
        (Subgroup.inclusion_injective H.normalCore_le)
    have hfact : Nat.card (Q ⧸ H.normalCore) ∣ r.factorial :=
      hR ▸ card_core_quotient_dvd_factorial H
    have hpcore : ¬ p ∣ Nat.card (Q ⧸ H.normalCore) := fun hd =>
      (not_le_of_gt hrp) (hp.dvd_factorial.mp (hd.trans hfact))
    have hcopCore : (Nat.card (Q ⧸ H.normalCore)).Coprime p :=
      (hp.coprime_iff_not_dvd.mpr hpcore).symm
    have hcore : Nat.card (Q ⧸ H.normalCore) ∣ (2 ^ u * r) * p ^ v := by
      have hd := H.normalCore.index_dvd_card
      rwa [H.normalCore.index_eq_card, hQ, ← mul_assoc] at hd
    have hdiv : Nat.card (Q ⧸ H.normalCore) ∣ 2 ^ u * r ^ 1 := by
      rw [pow_one]
      exact (hcopCore.pow_right v).dvd_of_dvd_mul_right hcore
    obtain ⟨b, c, hb, hc, he⟩ := exists_dvd_and_dvd_of_dvd_mul hdiv
    obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hb
    obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hr).mp hc
    let : Group.IsSolvable (Q ⧸ H.normalCore) := burnside_solvable he
    exact Group.isSolvable_of_subgroup_quotient H.normalCore

end Erdos1160

/--
info: 'Erdos1160.sylow_prime_sup_sylow_two_eq_top_of_nonsolvable_prime_times_prime_power' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sylow_prime_sup_sylow_two_eq_top_of_nonsolvable_prime_times_prime_power
