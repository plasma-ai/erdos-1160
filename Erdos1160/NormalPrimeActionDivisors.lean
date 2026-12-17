module

public import Erdos1160.NormalPrime
import Mathlib.GroupTheory.Sylow

/-!
# Divisor bounds for actions on a group of prime order

The common quotient through which all actions factor has the same prime
divisors as a subgroup of a product of cyclic automorphism groups.
-/

public section

open Subgroup

namespace Erdos1160

/-- The number of actions on a cyclic group of prime order is bounded by the
largest divisor of the acting group order supported on primes dividing `p - 1`. -/
theorem card_actions_on_prime_le_of_divisor_bound {p m b : ℕ} [Fact p.Prime]
    (hb : ∀ d ∈ m.divisors, (∀ r ∈ d.primeFactors, r ∣ p - 1) → d ≤ b)
    (Q : FiniteGrp.{0}) (hQ : Nat.card Q = m) : Nat.card (Q →* MulAut (CyclicPrime p)) ≤ b := by
  classical
  let A := MulAut (CyclicPrime p)
  let : Finite A := Finite.of_injective (fun e : MulAut (CyclicPrime p) => (e : CyclicPrime p → CyclicPrime p))
    DFunLike.coe_injective
  let (D : Type) [Group D] [Finite D] : Finite (D →* A) := Finite.of_injective
    (fun φ : D →* A => (φ : D → A)) DFunLike.coe_injective
  let N : Subgroup Q := ⨅ φ : Q →* A, φ.ker
  let : N.Normal := normal_iInf_normal fun φ => φ.normal_ker
  let lift (φ : Q →* A) := QuotientGroup.lift N φ (iInf_le _ φ)
  have hinj : Function.Injective lift := by
    intro f g he
    exact MonoidHom.ext fun x => DFunLike.congr_fun he ((QuotientGroup.mk' N) x)
  have hcyc : Nat.card (CyclicPrime p) = p := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hAut : Nat.card A = p - 1 := by
    change Nat.card (MulAut (CyclicPrime p)) = p - 1
    rw [IsCyclic.card_mulAut, hcyc, Nat.totient_prime (Fact.out : p.Prime)]
  calc
    _ ≤ Nat.card ((Q ⧸ N) →* A) := Nat.card_le_card_of_injective lift hinj
    _ ≤ Nat.card (Q ⧸ N) := card_actions_on_prime_le p (Q ⧸ N)
    _ ≤ b := by
      rw [← N.index_eq_card]
      apply hb N.index (Nat.mem_divisors.mpr ⟨hQ ▸ N.index_dvd_card, hQ ▸ Nat.card_pos.ne'⟩)
      intro r hr
      have hprime := Nat.prime_of_mem_primeFactors hr
      let : Fact r.Prime := ⟨hprime⟩
      by_contra hnot
      let P : Sylow r Q := default
      have hcop : (Nat.card P).Coprime (p - 1) := by
        rw [P.card_eq_multiplicity]
        exact (hprime.coprime_iff_not_dvd.mpr hnot).pow_left _
      have hle : P.toSubgroup ≤ N := by
        apply le_iInf
        intro φ x hx
        let y : P := ⟨x, hx⟩
        have h₁ : orderOf (φ x) ∣ Nat.card P :=
          (orderOf_map_dvd (φ.comp P.toSubgroup.subtype) y).trans (orderOf_dvd_natCard y)
        have h₂ : orderOf (φ x) ∣ p - 1 := hAut ▸ orderOf_dvd_natCard (φ x)
        exact MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hcop h₁ h₂))
      exact P.not_dvd_index ((Nat.dvd_of_mem_primeFactors hr).trans (index_dvd_of_le hle))

end Erdos1160

/--
info: 'Erdos1160.card_actions_on_prime_le_of_divisor_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_actions_on_prime_le_of_divisor_bound
