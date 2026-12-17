module

public import Erdos1160.ComplementSearch
public import Erdos1160.SmallDegreeExclusions

/-! # A finite test for nontrivial centralizer complements -/

@[expose] public section

open Finset Subgroup Erdos1160.SeedFifteen

namespace Erdos1160.CharacterRows

def complementTest (n p c : ℕ) : Bool :=
  complementaryDegrees n p c
    (degreePairs ((degreeTable n).filter fun d => 2 * p ≤ d) p (p - 1))
    (p - 1) 0 (p - 1 : ℕ) (-1) []

theorem ComplementRows.test {α : Type} [Fintype α] {n p c : ℕ} {d : α → ℕ} {e : α}
    (rows : ComplementRows d e n p c) (hp : 2 < p)
    (he : d e = 1) (hd : ∀ z, z ≠ e → d z ∈ degreeTable n) : complementTest n p c = true := by
  classical
  obtain ⟨u, hu, hpu, hu₂, v, f, hfe, hve, hm, hB, hw, hL, ⟨W, hdW, hlW, hZ⟩, hr⟩ := rows
  let S := univ.erase e
  let T := S.filter fun z => v z ≠ 0
  have hs (F : α → ℤ) : ∑ z ∈ T, F z * v z = (∑ z, F z * v z) - F e := by
    have h : ∑ z ∈ T, F z * v z = ∑ z ∈ S, F z * v z :=
      sum_subset (filter_subset _ _) fun z hz h =>
        mul_eq_zero_of_right _ (by simpa [T, hz] using h)
    rw [h, sum_erase_eq_sub (mem_univ e), hve, mul_one]
  have hv : ∑ z ∈ T, v z ^ 2 = ((p - 1 : ℕ) : ℤ) := by
    have h := hs v
    simp only [← sq, hve, hm] at h
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    exact h
  have hd' : ∑ z ∈ T, (d z : ℤ) * v z = -1 := by
    rw [hs (fun z => (d z : ℤ)), hw, he, Nat.cast_one, zero_sub]
  have hB' : ∑ z ∈ T, f z ^ 2 ≤ ((n / u : ℕ) : ℤ) - 1 := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun z _ _ => sq_nonneg (f z)) : ∑ z ∈ T, f z ^ 2 ≤ ∑ z ∈ S, f z ^ 2)
    rw [sum_erase_eq_sub (mem_univ e), hfe, hB, one_pow]
  have ht (z : α) (hz : z ∈ T) := hr z
    (mem_erase.mp (mem_filter.mp hz).1).1 (mem_filter.mp hz).2
  unfold complementTest
  rw [← hd']
  conv_lhs => arg 7; rw [← hv]
  refine complementaryDegrees_of_support v d f hu hpu hu₂ T ?_
    (fun z hz => (mem_filter.mp hz).2) (fun z hz => (ht z hz).2.2)
    _ 0 (fun z _ => Nat.zero_le _) hv.le hB' ?_
  · intro z hz
    have hsq := (single_le_sum (fun i _ => sq_nonneg (v i)) hz).trans_eq hv
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_coefficientRange hsq, mem_filter.mpr
      ⟨hd z (mem_erase.mp (mem_filter.mp hz).1).1, (ht z hz).2.1⟩⟩,
      (mem_filter.mp hz).2, (ht z hz).1⟩
  · rw [hs f, hL, hfe, hs (fun z => momentWeight n (d z) (f z)), he, hfe,
      show momentWeight n 1 1 = (n : ℤ) by simp [momentWeight], add_sub_cancel,
      complementaryTraces, decide_eq_true_eq, hZ]
    have hW : ((W : ℤ) ^ 2).toNat.sqrt = W := by
      rw [← Int.natCast_pow, Int.toNat_natCast, Nat.sqrt_eq']
    rw [hW]
    exact ⟨by omega, by omega, squareTest_of_square W, hdW, hlW⟩

/-- The class product test for a given Sylow subgroup with full automizer. -/
theorem test_of_full_normalizer {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    {p c : ℕ} [Fact p.Prime]
    (hp' : 2 < p) (h₂ : 2 ∣ Nat.card G) (hns : ¬ Group.IsSolvable G)
    (y : G) (P : Sylow p G) (hy : orderOf y = 2)
    (hyC : Nat.card P = p → ¬ 2 ∣ Nat.card (centralizer (P : Set G)) →
      p ∣ Nat.card (ConjClasses.mk y).carrier)
    (hP : Nat.card P = p) (hC : Nat.card (centralizer (P : Set G)) = p * c)
    (hF : Nat.card (normalizer (P : Set G)) = p * c * (p - 1)) (hlarge : c ≠ 1) :
    complementTest (Nat.card G) p c = true := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨K, hK, hk, hc, hN⟩ := prime_centralizer_complement P.toSubgroup hP P.not_dvd_index
  let : Fintype K := Fintype.ofFinite _
  have hkc : Nat.card K = c := Nat.eq_of_mul_eq_mul_left hp.pos (hk.symm.trans hC)
  rw [← hkc] at hlarge hF ⊢
  obtain ⟨t, ht, htK, htu⟩ : ∃ t : G, orderOf t = 2 ∧ (2 ∣ Nat.card K → t ∈ K) ∧
      (2 ∣ Nat.card K ∨ p ∣ Nat.card (ConjClasses.mk t).carrier) := by
    by_cases h : 2 ∣ Nat.card K
    · let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := K) 2 h
      exact ⟨t.val, (Subgroup.orderOf_coe t).trans ht, fun _ => t.property, .inl h⟩
    refine ⟨y, hy, fun h' => (h h').elim, .inr (hyC hP ?_)⟩
    rw [hC, ← hkc]
    exact fun hd => h ((Nat.prime_two.dvd_mul.mp hd).resolve_left
      (hp.odd_of_ne_two (by omega)).not_two_dvd_nat)
  have h := complement_rows hp' hns P hP K hK hk hc hN hF hlarge t ht htK htu
  exact h.test hp' degree_one (degree_mem rfl h₂ hns)

theorem exists_complement_test {n p a : ℕ} {B : Finset ℕ}
    {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    (hp : p.Prime) (hp' : 2 < p) (hn : 2 < n) (h₂ : 2 ∣ n) (he : n = p * a)
    (hna : ¬ p ∣ a) (htest : FullFusion n p a B) (hlarge : ∀ c ∈ B, c ≠ 1)
    (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G) :
    ∃ P : Sylow p G, Nat.card P = p ∧ ∃ c ∈ B, complementTest n p c = true ∧
      Nat.card (centralizer (P : Set G)) = p * c ∧
      Nat.card (normalizer (P : Set G)) = p * c * (p - 1) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨y, P, hy, hyC⟩ := select_sylow (G := G) (p := p) (hG ▸ h₂)
    (by rw [hG, he]; exact dvd_mul_right _ _)
  obtain ⟨hP, c, hcB, hC, hF⟩ := htest.normalizer hn h₂ he hna hG hns P
  have h := test_of_full_normalizer hp' (hG ▸ h₂) hns y P hy hyC hP hC hF (hlarge c hcB)
  rw [hG] at h
  exact ⟨P, hP, c, hcB, h, hC, hF⟩

theorem simple_zero_of_complement_test {n p a : ℕ} {B : Finset ℕ}
    (hp : p.Prime) (hp' : 2 < p) (hn : 2 < n) (h₂ : 2 ∣ n) (he : n = p * a)
    (hna : ¬ p ∣ a) (htest : FullFusion n p a B)
    (hcheck : ∀ c ∈ B, c ≠ 1 ∧ complementTest n p c = false) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  apply simple_count_zero_of_false hn h₂
  intro G _ _ _ hG hns
  obtain ⟨_, _, c, hc, ht, _⟩ := exists_complement_test hp hp' hn h₂ he hna htest
    (fun c hc => (hcheck c hc).1) hG hns
  exact Bool.false_ne_true ((hcheck c hc).2.symm.trans ht)

end Erdos1160.CharacterRows
