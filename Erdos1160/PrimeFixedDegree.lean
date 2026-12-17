module

public import Erdos1160.NontrivialEigenvalues
public import Erdos1160.PrimeTraceCongruence

/-!
# Degree restrictions from a prime-centralizer complement

If the dimension fixed by the complement is prime to the Sylow prime,
it is congruent to the degree. Each nontrivial eigenvalue of an element
of the complement has multiplicity divisible by the Sylow prime.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160.CharacterRows

variable {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G] {p : ℕ} [Fact p.Prime]

/-- For a nonprincipal character, a nontrivial complement also forces
the degree to be at least twice the Sylow prime. -/
theorem fixed_degree_constraints (hns : ¬ Group.IsSolvable G)
    (P K : Subgroup G) [Fintype K] (hP : Nat.card P = p)
    (hK : K ≤ centralizer (P : Set G))
    (hN : ∀ g ∈ normalizer (P : Set G), ∀ k ∈ K, g * k * g⁻¹ ∈ K)
    {t r : ℕ} (hNc : Nat.card (normalizer (P : Set G)) = p * t)
    (hG : Nat.card G = p * t * r) (hr : r ≡ 1 [MOD p]) (ht : ¬ p ∣ t)
    (hc : ¬ p ∣ Nat.card K) (χ : Irr G) (hχ : χ ≠ Irr.one)
    {a : ℕ} (ha : ¬ p ∣ a) (hA : ∑ k : K, χ k.val = (Nat.card K : ℂ) * a) :
    (p : ℤ) ∣ (χ.degreeNat : ℤ) - a ∧ (Nat.card K ≠ 1 → 2 * p ≤ χ.degreeNat) := by
  classical
  constructor
  · have h := weighted_trace_congruence P K hP hK hN hNc hG hr ht hc χ ha hA
      (fun k : K => k) hc (v := a) (fun _ => 1) (fun _ => isIntegral_one)
      (b := 1) (by simp [Nat.card_eq_fintype_card]) (by simpa using hA)
    rw [mul_one, ← neg_sub] at h
    exact dvd_neg.mp h
  intro hlarge
  obtain ⟨k, hk⟩ : ∃ k : K, k.val ≠ 1 := by
    by_contra! h
    have : Subsingleton K := ⟨fun a b => Subtype.ext ((h a).trans (h b).symm)⟩
    exact hlarge (Nat.card_eq_one_iff_unique.mpr ⟨this, inferInstance⟩)
  let q := Nat.card K
  have hq : q ≠ 0 := Nat.card_pos.ne'
  have hpow : k.val ^ q = 1 := orderOf_dvd_iff_pow_eq_one.mp (K.orderOf_dvd_natCard k.property)
  obtain ⟨u, hu, hd, he⟩ := character_eigenvalues hns χ k.val hq hpow
  have hne : ∃ i, u i ≠ 1 := by
    by_contra! h
    apply nonprincipal_norm_ne_degree hns hχ hk
    simpa [h] using congrArg norm (he 1)
  rw [← Fintype.card_fin χ.degreeNat]
  refine degree_lower_bound (Fact.out : p.Prime) hc u hu hd hne ?_
  intro i hi
  obtain ⟨hint, hsum, hmul⟩ := eigenvalue_weights hq u hu (u i) (hu i) hi
  let y (j : Fin q) := k ^ j.val
  have h := weighted_trace_congruence P K hP hK hN hNc hG hr ht hc χ ha hA y
    (by simpa [q] using hc : ¬ p ∣ Nat.card (Fin q))
    (v := (#{j | u j = u i} : ℤ)) (fun j => (u i)⁻¹ ^ j.val) hint (b := 0)
    (by rw [hsum, Int.cast_zero, mul_zero]) (by simpa [y, he] using hmul)
  rw [mul_zero, sub_zero] at h
  exact Int.natCast_dvd_natCast.mp h

end Erdos1160.CharacterRows
