module

public import Erdos1160.CoprimeSylowAutomorphismProduct
public import Erdos1160.SplitActionCount
public import Mathlib.GroupTheory.Transfer

import Erdos1160.GroupExtensionRank
import Erdos1160.SolvableOddAutomorphism
import Erdos1160.SylowCore
import OddOrder.FeitThompson

/-!
# Counts with a cyclic Sylow two-subgroup

Burnside transfer supplies a normal odd complement. A cyclic binary
complement needs one generator, so each odd kernel class is charged
only the order of a Sylow two-subgroup of its automorphism group.
-/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160

/-- A finite group has a cyclic Sylow two-subgroup. -/
def HasCyclicSylowTwo (G : FiniteGrp.{0}) : Prop :=
  ∃ P : Sylow 2 G, IsCyclic P

/-- A cyclic prime-power complement needs one generator, so the number
of split extension classes for a fixed kernel is at most the order of
a Sylow subgroup of its automorphism group. -/
theorem gWith_cyclic_prime_power_split_le_of_sylow_aut (N C : FiniteGrp.{0}) (n : ℕ)
    {p : ℕ} [Fact p.Prime] (hC : IsPGroup p C) [IsCyclic C] (S : Sylow p (MulAut N)) :
    gWith (HasSplitPresentation N C) n ≤ Nat.card S := by
  simpa only [pow_one] using gWith_split_le_of_sylow_aut N C n (Nat.card S) 1 hC
    rank_le_one_of_isCyclic S le_rfl Nat.card_pos

/-- A cyclic Sylow two-subgroup splits over a normal odd subgroup.
The complement action is expressed on the cyclic group of order `2^a`. -/
theorem cyclic_sylow_two_split {G : Type*} [Group G] [Finite G] {a q : ℕ}
    (ha : 0 < a) (hq : Odd q) (hG : Nat.card G = 2 ^ a * q)
    (P : Sylow 2 G) (hcyclic : IsCyclic P) :
    ∃ N : Subgroup G, Nat.card N = q ∧ N.Normal ∧
      ∃ φ : Multiplicative (ZMod (2 ^ a)) →* MulAut N,
        Nonempty (G ≃* N ⋊[φ] Multiplicative (ZMod (2 ^ a))) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsCyclic P := hcyclic
  let : NeZero (2 ^ a : ℕ) := ⟨(Nat.two_pow_pos a).ne'⟩
  obtain ⟨hP, hindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul P hG hq.not_two_dvd_nat
  have hmin : (Nat.card G).minFac = 2 :=
    (Nat.minFac_eq_two_iff _).mpr (hG ▸ (dvd_pow (dvd_refl 2) ha.ne').trans (dvd_mul_right _ _))
  let N := (MonoidHom.transferSylow P (hcyclic.normalizer_le_centralizer hmin)).ker
  have hN : N.IsComplement' (P : Subgroup G) := hcyclic.isComplement' hmin
  let e : P ≃* Multiplicative (ZMod (2 ^ a)) := mulEquivOfCyclicCardEq (by simpa using hP)
  exact ⟨N, hN.index_eq_card.symm.trans hindex, inferInstance, _,
    ⟨(SemidirectProduct.mulEquivSubgroup hN).symm.trans
      (SemidirectProduct.congr' (MulEquiv.refl N) e)⟩⟩

/-- A uniform bound on the automorphism Sylow orders of the odd kernels
bounds the cyclic Sylow two family at every positive binary exponent. -/
theorem gWith_cyclicSylowTwo_le_of_sylow_aut_bound {a q B : ℕ} (ha : 0 < a) (hq : Odd q)
    (hB : ∀ N : FiniteGrp.{0}, Nat.card N = q → ∀ S : Sylow 2 (MulAut N), Nat.card S ≤ B) :
    gWith HasCyclicSylowTwo (2 ^ a * q) ≤ B * g q := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : NeZero (2 ^ a : ℕ) := ⟨(Nat.two_pow_pos a).ne'⟩
  let C := FiniteGrp.of (Multiplicative (ZMod (2 ^ a)))
  let : IsCyclic C := inferInstanceAs (IsCyclic (Multiplicative (ZMod (2 ^ a))))
  have hC : IsPGroup 2 C := IsPGroup.of_card (n := a)
    (by change Nat.card (Multiplicative (ZMod (2 ^ a))) = 2 ^ a; simp)
  have hsub : classesWith HasCyclicSylowTwo (2 ^ a * q) ⊆
      classesWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = q ∧ HasSplitPresentation N C E)
        (2 ^ a * q) := by
    rintro _ ⟨G, ⟨hG, P, hP⟩, rfl⟩
    obtain ⟨N, hN, _, φ, hsplit⟩ := cyclic_sylow_two_split ha hq hG P hP
    exact ⟨G, ⟨hG, FiniteGrp.of N, hN, φ, hsplit⟩, rfl⟩
  refine (Set.ncard_le_ncard hsub (classesWith_finite _ _)).trans ?_
  rw [mul_comm B]
  apply gWith_split_le_of_fixed_complement_bound
  intro N hN
  let S : Sylow 2 (MulAut N) := default
  exact (gWith_cyclic_prime_power_split_le_of_sylow_aut N C _ hC S).trans (hB N hN S)

/-- At every even order, the cyclic Sylow two family uses at most the
square of the odd part per odd kernel class. -/
theorem gWith_cyclicSylowTwo_le {a q : ℕ} (ha : 0 < a) (hq : Odd q) :
    gWith HasCyclicSylowTwo (2 ^ a * q) ≤ q ^ 2 * g q := by
  apply gWith_cyclicSylowTwo_le_of_sylow_aut_bound ha hq
  intro N hN S
  have hodd : Odd (Nat.card N) := hN ▸ hq
  let : Group.IsSolvable N := OddOrder.feitThompson hodd
  exact (card_sylow_two_mulAut_odd_solvable_le hodd S).trans_eq (by rw [hN])

/-- The cyclic Sylow two count also admits the product of local linear
bounds determined by the prime factorization of the odd order. -/
theorem gWith_cyclicSylowTwo_le_prod_linear {a q : ℕ} (ha : 0 < a) (hq : Odd q) :
    gWith HasCyclicSylowTwo (2 ^ a * q) ≤
      (∏ p ∈ q.primeFactors, sylowLinearBound 2 p (q.factorization p)) * g q := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply gWith_cyclicSylowTwo_le_of_sylow_aut_bound ha hq
  intro N hN S
  have hodd : Odd (Nat.card N) := hN ▸ hq
  exact (card_sylow_mulAut_le_prod_linear_of_not_dvd_card hodd.not_two_dvd_nat S).trans_eq
    (by rw [hN])

end Erdos1160

/-- info: 'Erdos1160.gWith_cyclicSylowTwo_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_cyclicSylowTwo_le

/-- info: 'Erdos1160.gWith_cyclicSylowTwo_le_prod_linear' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_cyclicSylowTwo_le_prod_linear
