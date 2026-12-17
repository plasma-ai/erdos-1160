module

public import Erdos1160.SharedLineQuotient

/-!
# Excluding simple groups by the quotient of a line normalizer

The normalizer index and the multiplicity of a shared line determine
the order of the quotient. Every surviving order must allow more than
one Sylow subgroup at the marked prime.
-/

@[expose] public section

open Subgroup Equiv Erdos1160.SeedThirteen Erdos1160.SeedFourteen

namespace Erdos1160.SharedLine

def Test (n p m : ℕ) (S : Finset ℕ) : Prop :=
  ∀ r ∈ socleFactoredDivisors m, LineTestAt n p m 1 r fun i _ _ => n / i / p ∈ S

instance (n p m : ℕ) (S : Finset ℕ) : Decidable (Test n p m S) := by
  unfold Test
  infer_instance

theorem simple_zero {n p m : ℕ} {S : Finset ℕ} (hp : p.Prime) (hn : n = p ^ 2 * m)
    (hm : ¬ p ∣ m) (hm₁ : 1 < m) (hS : ∀ X : FiniteGrp.{0}, Nat.card X ∈ S → HasNormalPrime p X)
    (htest : Test n p m S) : gWith (fun G => IsSimpleGroup G) n = 0 := by
  change (classesWith (fun G => IsSimpleGroup G) n).ncard = 0
  rw [Set.ncard_eq_zero (classesWith_finite _ n)]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨G, ⟨hG, hi⟩, rfl⟩
  let : IsSimpleGroup G := hi
  let : Fact p.Prime := ⟨hp⟩
  have hP (P : Sylow p G) := sylow_card_index_of_card_eq_prime_pow_mul P (hG.trans hn) hm
  let U : Sylow p G := default
  have hr : Nat.card (Sylow p G) ∈ socleFactoredDivisors m := by
    rw [socleFactoredDivisors_eq]
    exact Nat.mem_divisors.mpr ⟨(hP U).2 ▸ U.card_dvd_index, by omega⟩
  have hact : ¬ ∃ f : G →* Perm (Fin 1), Function.Injective f := by
    rintro ⟨f, hf⟩
    have hle := Nat.card_le_card_of_injective f hf
    rw [Nat.card_perm, Nat.card_fin, Nat.factorial_one] at hle
    exact (Finite.one_lt_card (α := G)).not_ge hle
  obtain ⟨P, Q, hne, hR, _, _, _, hmem⟩ :=
    shared_pair_of_no_embedding hp hG hn hm hm₁ hact (htest _ hr)
  let H := normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) : Set G)
  obtain ⟨X, hX, hfalse⟩ := quotient (fun T => (hP T).1) P Q hne hR
  have hc : Nat.card H = n / H.index := by
    rw [← hG, ← H.card_mul_index,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)]
  apply hfalse
  apply hS
  rw [hX, hc]
  exact hmem

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def exclusions : List ℕ := [116160, 130680, 196020, 213444, 232320, 243936, 261360]

theorem eleven_zero {n : ℕ} (h : n ∈ exclusions) : gWith (fun G => IsSimpleGroup G) n = 0 := by
  have tests : ∀ v ∈ exclusions, v = 11 ^ 2 * (v / 121) ∧ ¬ 11 ∣ v / 121 ∧ 1 < v / 121 ∧
      Test v 11 (v / 121) elevenOrders := by decide +kernel
  obtain ⟨hn, hm, hm₁, ht⟩ := tests _ h
  exact simple_zero (by decide : Nat.Prime 11) hn hm hm₁ normal_eleven ht

end Erdos1160.SharedLine

/-- info: 'Erdos1160.SharedLine.eleven_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SharedLine.eleven_zero
