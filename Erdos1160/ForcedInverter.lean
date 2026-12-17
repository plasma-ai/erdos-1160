module

public import Erdos1160.SimpleCharacterTest
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.SimpleCharacterTest

/-!
# Identifying a self-centralizing Sylow subgroup and its normalizer

Some centralizer orders force two specific degrees in the character
rows. If their involution traces need distinct class sizes then those
centralizers cannot occur.
-/

@[expose] public section

open Finset Subgroup Erdos1160.SeedThirteen Erdos1160.SeedFifteen

namespace Erdos1160.CharacterRows

def ForcedInverter (n p a t d e : ℕ) : Prop :=
  ∀ r ∈ socleFactoredDivisors a, primeSylowIncidenceConditions 3 n p r →
    ∀ b ∈ socleFactoredDivisors (p - 1), 1 < b → p * b ∣ n / r →
      n / r = p * b ∧ b = t ∨ (n / r ≠ p * b ∧
        (¬ characterChoice n p r b 1 0 ∨
          2 ∣ n / r / (p * b) ∧ ¬ characterChoice n p r b 1 d ∧ ¬ characterChoice n p r b 1 e ∧
          ∀ u ∈ socleFactoredDivisors n, InvolutionValue n p u d → ¬ InvolutionValue n p u e))

instance (n p a t d e : ℕ) : Decidable (ForcedInverter n p a t d e) := by
  unfold ForcedInverter
  infer_instance

theorem ForcedInverter.normalizer {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    {n p a t d e : ℕ} [Fact p.Prime] (htest : ForcedInverter n p a t d e)
    (hn : 2 < n) (h₂ : 2 ∣ n) (he : n = p * a) (hna : ¬ p ∣ a)
    (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G) (P : Sylow p G) :
    Nat.card P = p ∧ Nat.card (centralizer (P : Set G)) = p ∧
      Nat.card (Subgroup.normalizer (P : Set G)) = p * t := by
  classical
  obtain ⟨hP, r, hr, hcond, b, hb, hc, hC⟩ := actual_choice hn h₂ he hna hG hns P (few_one G)
  have h := realized_choice hc
  have hp : p.Prime := Fact.out
  have h1 : n / r = p * b := by
    rcases htest r hr hcond b hb h.1 h.2.1 with h' | ⟨_, h'⟩
    · exact h'.1
    obtain ⟨hev, hd, he, hbad⟩ := h'.resolve_left (not_not.mpr h)
    obtain ⟨u, hu, hval⟩ := hc
    rw [socleFactoredDivisors_eq] at hbad
    exact (hbad u hu (Classical.byContradiction fun h => hd (hval d (.inr ⟨hev, h⟩)))
      (Classical.byContradiction fun h => he (hval e (.inr ⟨hev, h⟩)))).elim
  rw [h1, Nat.div_self (Nat.mul_pos hp.pos (by have := h.1; omega)), mul_one] at hC
  obtain ⟨_, hN, hr', hcond'⟩ := actual_incidence_conditions 3 hn hG he hna hns P
  obtain ⟨hv, hd, hgt⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
  rw [hC, hN] at hv
  rw [← socleFactoredDivisors_eq] at hr'
  have htest' := htest _ hr' hcond' _ (by
    rw [socleFactoredDivisors_eq]
    exact Nat.mem_divisors.mpr ⟨hd, (Nat.sub_pos_of_lt hp.one_lt).ne'⟩)
    hgt (dvd_of_eq hv)
  have hbt := htest'.resolve_right (fun he => he.1 hv.symm)
  exact ⟨hP, hC, hN.trans (hbt.1.trans (congrArg (p * ·) hbt.2))⟩

end Erdos1160.CharacterRows
