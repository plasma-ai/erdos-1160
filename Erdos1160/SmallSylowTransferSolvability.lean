module

public import Erdos1160.PrimeSquareAutOrder
public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.Transfer
public import Mathlib.GroupTheory.Solvable

/-!
# Solvability from the possible Sylow normalizer indices

For an abelian Sylow subgroup of prime or prime-square order, a coprime
bound on the normalizer action gives a normal complement by transfer.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- An automorphism order multiple for a group of order `p` or `p ^ 2`. -/
def smallSylowAutMultiple (p e : ℕ) : ℕ :=
  if e = 1 then p - 1 else (p ^ 2 - 1) * (p ^ 2 - p)

/-- When every group of the Sylow index is solvable, it suffices that
each nontrivial Sylow count forces a trivial normalizer action. -/
theorem isSolvable_of_small_sylow_transfer {p e m : ℕ} [Fact p.Prime]
    (he : e = 1 ∨ e = 2) (hm : 0 < m) (hp : ¬ p ∣ m)
    (hcounts : ∀ d ∈ m.divisors, d ≡ 1 [MOD p] → d ≠ 1 →
      (m / d).Coprime (smallSylowAutMultiple p e))
    (hsm : ∀ H : FiniteGrp.{0}, Nat.card H = m → Group.IsSolvable H)
    (G : FiniteGrp.{0}) (hG : Nat.card G = p ^ e * m) : Group.IsSolvable G := by
  let P : Sylow p G := default
  obtain ⟨hP, hindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul P hG hp
  let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
  let d := Nat.card (Sylow p G)
  by_cases hd : d = 1
  · let : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp hd.le
    let : (P : Subgroup G).Normal := P.normal_of_subsingleton
    let : Group.IsSolvable (G ⧸ (P : Subgroup G)) :=
      hsm (FiniteGrp.of _) ((P : Subgroup G).index_eq_card.symm.trans hindex)
    exact Group.isSolvable_of_subgroup_quotient (P : Subgroup G)
  have hdiv : d ∣ m := hindex ▸ P.card_dvd_index
  have hcop := hcounts d (Nat.mem_divisors.mpr ⟨hdiv, hm.ne'⟩) (card_sylow_modEq_one p G) hd
  let : IsMulCommutative P := by
    rcases he with rfl | rfl
    · exact (isCyclic_of_prime_card (hP.trans (pow_one p))).isMulCommutative
    · exact IsPGroup.isMulCommutative_of_card_eq_prime_sq hP
  have hAut : Nat.card (MulAut P) ∣ smallSylowAutMultiple p e := by
    rcases he with rfl | rfl
    · let : IsCyclic P := isCyclic_of_prime_card (hP.trans (pow_one p))
      rw [IsCyclic.card_mulAut, hP, pow_one, Nat.totient_prime (Fact.out : p.Prime)]
      exact dvd_refl _
    · exact card_mulAut_prime_square_dvd (Fact.out : p.Prime) hP
  let N := normalizer (P : Set G)
  let C := centralizer (P : Set G)
  have hmul : (P : Subgroup G).relIndex N * d = m := by
    rw [show d = N.index from P.card_eq_index_normalizer]
    exact (relIndex_mul_index (show (P : Subgroup G) ≤ N from le_normalizer)).trans hindex
  have hau : C.relIndex N ∣ Nat.card (MulAut P) := by
    have h := card_dvd_of_injective _ (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
    rwa [normalizerMonoidHom_ker, ← index, ← relIndex] at h
  have hrel : C.relIndex N ∣ m / d := by
    rw [← hmul, Nat.mul_div_cancel _ (Nat.card_pos : 0 < Nat.card (Sylow p G))]
    exact relIndex_dvd_of_le_left N P.le_centralizer
  have hc : N ≤ C := relIndex_eq_one.mp (Nat.eq_one_of_dvd_coprimes hcop hrel (hau.trans hAut))
  let K := (MonoidHom.transferSylow P hc).ker
  have hcomp := MonoidHom.ker_transferSylow_isComplement' P hc
  let : Group.IsSolvable K := hsm (FiniteGrp.of _) (hcomp.index_eq_card.symm.trans hindex)
  have hquot : Nat.card (G ⧸ K) = p ^ e :=
    K.index_eq_card.symm.trans (hcomp.symm.index_eq_card.trans hP)
  let : Group.IsNilpotent (G ⧸ K) := (IsPGroup.of_card hquot).isNilpotent
  exact Group.isSolvable_of_subgroup_quotient K

end Erdos1160

/--
info: 'Erdos1160.isSolvable_of_small_sylow_transfer' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isSolvable_of_small_sylow_transfer
