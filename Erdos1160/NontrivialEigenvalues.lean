module

public import Erdos1160.TraceEigenbasis

/-! # The multiplicity of nontrivial eigenvalues -/

@[expose] public section

open Finset

namespace Erdos1160.CharacterRows

variable {q : ℕ} {ι : Type*} [Fintype ι]

private theorem sum_geometric {z : ℂ} (hz : z ^ q = 1) (hne : z ≠ 1) :
    ∑ j : Fin q, z ^ j.val = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => z ^ j), geom_sum_eq hne, hz, sub_self, zero_div]

/-- Weight the traces of the powers by a nontrivial inverse root of unity.
The sum gives the multiplicity times the order. -/
theorem eigenvalue_weights (hq : q ≠ 0) (u : ι → ℂ) (hu : ∀ i, u i ^ q = 1)
    (z : ℂ) (hz : z ^ q = 1) (hne : z ≠ 1) [DecidableEq ℂ] :
    (∀ j : Fin q, IsIntegral ℤ (z⁻¹ ^ j.val)) ∧
    (∑ j : Fin q, z⁻¹ ^ j.val) = 0 ∧
    ∑ j : Fin q, z⁻¹ ^ j.val * (∑ i, u i ^ j.val) = (q : ℂ) * #{i | u i = z} := by
  have hzero : z ≠ 0 := by intro h; simp [h, hq] at hz
  have hz' : z⁻¹ ^ q = 1 := by rw [inv_pow, hz, inv_one]
  have hi : IsIntegral ℤ z⁻¹ := by
    refine ⟨Polynomial.X ^ q - Polynomial.C (1 : ℤ), Polynomial.monic_X_pow_sub_C 1 hq, ?_⟩
    simp [hz']
  refine ⟨fun j => hi.pow j.val, sum_geometric hz' (inv_ne_one.mpr hne), ?_⟩
  have hs (i : ι) :
      ∑ j : Fin q, (z⁻¹ * u i) ^ j.val = if u i = z then (q : ℂ) else 0 := by
    by_cases he : u i = z
    · simp [he, hzero]
    rw [ite_eq_right he]
    exact sum_geometric (by rw [mul_pow, hz', hu, one_mul])
      (fun h => he ((inv_mul_eq_one₀ hzero).mp h).symm)
  simp_rw [mul_sum, ← mul_pow]
  rw [sum_comm]
  simp_rw [hs]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- When all nontrivial eigenvalue multiplicities are divisible by a prime
coprime to the order, a nonidentity action of determinant one has dimension
at least twice that prime. -/
theorem degree_lower_bound [DecidableEq ℂ] {p : ℕ} (hp : p.Prime) (hq : ¬ p ∣ q)
    (u : ι → ℂ) (hu : ∀ i, u i ^ q = 1) (hprod : ∏ i, u i = 1)
    (hne : ∃ i, u i ≠ 1) (hm : ∀ i, u i ≠ 1 → p ∣ #{j | u j = u i}) :
    2 * p ≤ Fintype.card ι := by
  classical
  obtain ⟨i, hi⟩ := hne
  let S (k : ι) := univ.filter fun l => u l = u k
  have hle (k : ι) (hk : u k ≠ 1) : p ≤ (S k).card :=
    Nat.le_of_dvd (card_pos.mpr ⟨k, by simp [S]⟩) (hm k hk)
  by_contra! hd
  have hcard : (S i).card = p := by
    have hle' : (S i).card ≤ Fintype.card ι := card_le_univ _
    obtain ⟨a, ha⟩ := (show p ∣ (S i).card from hm i hi)
    have ha' := hle i hi
    have : a ≤ 1 := by
      by_contra! h
      have h' := Nat.mul_le_mul_left p (show 2 ≤ a by omega)
      omega
    have := Nat.mul_le_mul_left p this
    omega
  have hsingle (k : ι) (hk : k ∉ S i) : u k = 1 := by
    by_contra h
    have hdis : Disjoint (S i) (S k) := by
      apply disjoint_left.mpr
      intro j hji hjk
      exact hk (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hjk).2.symm.trans
        (mem_filter.mp hji).2⟩)
    have hcard' := card_le_univ (S i ∪ S k)
    rw [card_union_of_disjoint hdis] at hcard'
    have := hle k h
    omega
  have hx : u i ^ p = 1 := calc
    _ = ∏ k ∈ S i, u i := by rw [prod_const, hcard]
    _ = ∏ k ∈ S i, u k := prod_congr rfl fun k hk => (mem_filter.mp hk).2.symm
    _ = ∏ k, u k := prod_subset (subset_univ _) fun k _ => hsingle k
    _ = 1 := hprod
  exact hi (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes
    (hp.coprime_iff_not_dvd.mpr hq) (orderOf_dvd_of_pow_eq_one hx)
    (orderOf_dvd_of_pow_eq_one (hu i))))

end Erdos1160.CharacterRows
