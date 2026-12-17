module

public import Erdos1160.CharacterRowCriterion
public import Erdos1160.PrimeSylowNormalizerIncidence

import Erdos1160.PrimeDegreeBasics
import Erdos1160.PrimeToDegreeCount
import all Erdos1160.PrimeSylowNormalizerIncidence

/-!
# Simple group exclusions using Sylow subgroups of prime order

One prime supplies the degree equations. If a second prime has a
self-centralizing Sylow subgroup, its bound on the number of characters
of coprime degree further restricts the common exceptional degree.
-/

@[expose] public section

open Finset Subgroup Erdos1160.SeedThirteen Erdos1160.CharacterRows

namespace Erdos1160.SeedFifteen

/-- The possible normalizer and character data for a Sylow subgroup. -/
def characterChoice (n p r t q bad : ℕ) : Prop :=
  1 < t ∧ p * t ∣ n / r ∧ characterSearch n p t (n / r / (p * t)) q bad = true

instance (n p r t q bad : ℕ) : Decidable (characterChoice n p r t q bad) := by
  unfold characterChoice
  infer_instance

private def RealizedChoice (n p r t q : ℕ) : Prop :=
  ∃ u ∈ n.divisors, ∀ b, (b = 0 ∨ 2 ∣ n / r / (p * t) ∧ ¬ InvolutionValue n p u b) →
    characterChoice n p r t q b

private theorem realized_choice {n p r t q : ℕ} (h : RealizedChoice n p r t q) :
    characterChoice n p r t q 0 := by
  obtain ⟨_, _, he⟩ := h
  exact he 0 (Or.inl rfl)

private def FewCoprime (G : Type) [Group G] [Fintype G] (q : ℕ) : Prop :=
  ∀ S : Finset (Irr G), Irr.one ∉ S → (∀ z ∈ S, ¬ q ∣ z.degreeNat) → S.card ≤ q - 1

private theorem few_one (G : Type) [Group G] [Fintype G] : FewCoprime G 1 := by
  intro S _ h
  have hz : S = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => h z hz (one_dvd _)
  simp [hz]

private theorem actual_choice_at_count {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    {n p a q : ℕ} [Fact p.Prime] (hn : 2 < n) (h₂ : 2 ∣ n)
    (he : n = p * a) (hna : ¬ p ∣ a) (hG : Nat.card G = n)
    (hns : ¬ Group.IsSolvable G) (P : Sylow p G) (hq : FewCoprime G q) :
    let r := Nat.card (Sylow p G)
    Nat.card P = p ∧ r ∈ socleFactoredDivisors a ∧ primeSylowIncidenceConditions 3 n p r ∧
      ∃ t ∈ socleFactoredDivisors (p - 1), RealizedChoice n p r t q ∧
        Nat.card (centralizer (P : Set G)) = p * (n / r / (p * t)) := by
  classical
  have hp : p.Prime := Fact.out
  obtain ⟨hP, hN, hr, hcond⟩ := actual_incidence_conditions 3 hn hG he hna hns P
  let r := Nat.card (Sylow p G)
  obtain ⟨t, c, ht, hdiv, hsize, hC, v, s, h, D, E, hs, hve, hne, hk, hE, hnorm, hw,
    u, hu, _, _, _, _, hres⟩ :=
    prime_character_constraints hns P hP
  have hn' : n / r = c * (p * t) := by
    rw [← hN, hsize]
    ac_rfl
  have hpt : 0 < p * t := Nat.mul_pos hp.pos (by omega)
  have hval : n / r / (p * t) = c := by rw [hn', Nat.mul_div_cancel _ hpt]
  rw [hG] at hu hres
  refine ⟨hP, by rwa [socleFactoredDivisors_eq], hcond, t, ?_,
    ⟨u, hu, ?_⟩, by rw [hval, hC]⟩
  · rw [socleFactoredDivisors_eq]
    exact Nat.mem_divisors.mpr ⟨hdiv, (Nat.sub_pos_of_lt hp.one_lt).ne'⟩
  intro bad hb
  rw [hval] at hb
  refine ⟨ht, hn' ▸ dvd_mul_left _ _, ?_⟩
  rw [hval]
  have hD : E.card ≤ q - 1 ∨ q ∣ D := by
    refine or_iff_not_imp_right.mpr fun h => hq E hne fun z hz => ?_
    rwa [(hE z hz).1]
  have hone : (Irr.one : Irr G).degreeNat = 1 := by
    have h : ((Irr.one : Irr G).degreeNat : ℂ) = 1 := by
      rw [← Irr.degreeNat_spec]
      exact Irr.one_apply _
    exact_mod_cast h
  refine characterSearch_of_rows hp ht Irr.degreeNat Irr.one hone ?_ ?_ v s h D q E hs hve hne
    hk hD hE hnorm hw (hres bad hb)
  · intro z hz
    apply mem_degreeTable (by omega)
    rw [← hG]
    exact degree_bounds hns (hG ▸ h₂) z hz
  · rw [← hG]
    have hsum := Irr.sum_sq_degree (G := G)
    simp only [Irr.degreeNat_spec] at hsum
    exact_mod_cast hsum

private theorem actual_choice {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]
    {n p a q : ℕ} [Fact p.Prime] (hn : 2 < n) (h₂ : 2 ∣ n)
    (he : n = p * a) (hna : ¬ p ∣ a) (hG : Nat.card G = n)
    (hns : ¬ Group.IsSolvable G) (P : Sylow p G) (hq : FewCoprime G q) :
    Nat.card P = p ∧ ∃ r ∈ socleFactoredDivisors a, primeSylowIncidenceConditions 3 n p r ∧
      ∃ t ∈ socleFactoredDivisors (p - 1), RealizedChoice n p r t q ∧
        Nat.card (centralizer (P : Set G)) = p * (n / r / (p * t)) := by
  obtain ⟨hP, hr, hcond, ht⟩ := actual_choice_at_count hn h₂ he hna hG hns P hq
  exact ⟨hP, Nat.card (Sylow p G), hr, hcond, ht⟩

/-- A character row must exist for the specified Sylow count. When the
centralizer complement has even order, a single involution class size
must allow every degree that occurs in all such rows. -/
def characterAtCount (n p r : ℕ) : Prop :=
  ∃ t ∈ socleFactoredDivisors (p - 1), characterChoice n p r t 1 0 ∧
    (2 ∣ n / r / (p * t) → ∃ u ∈ socleFactoredDivisors n, ∀ d ∈ degreeTable n,
      ¬ InvolutionValue n p u d → characterChoice n p r t 1 d)

instance (n p r : ℕ) : Decidable (characterAtCount n p r) := by
  unfold characterAtCount
  infer_instance

theorem characterAtCount_of_simple {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {n p a : ℕ} [Fact p.Prime] (hn : 2 < n) (h₂ : 2 ∣ n)
    (he : n = p * a) (hna : ¬ p ∣ a) (hG : Nat.card G = n)
    (hns : ¬ Group.IsSolvable G) :
    characterAtCount n p (Nat.card (Sylow p G)) := by
  let : Fintype G := Fintype.ofFinite G
  let P : Sylow p G := default
  obtain ⟨_, _, _, t, ht, hc, _⟩ := actual_choice_at_count hn h₂ he hna hG hns P (few_one G)
  refine ⟨t, ht, realized_choice hc, ?_⟩
  intro h
  obtain ⟨u, hu, hrow⟩ := hc
  rw [← socleFactoredDivisors_eq] at hu
  exact ⟨u, hu, fun d _ hd => hrow d (Or.inr ⟨h, hd⟩)⟩

private theorem simple_zero_of_few {n p a q : ℕ} (hp : p.Prime)
    (hn : 2 < n) (h₂ : 2 ∣ n) (he : n = p * a) (hna : ¬ p ∣ a)
    (hfew : ∀ (G : Type) [Group G] [Fintype G] [IsSimpleGroup G], Nat.card G = n →
      ¬ Group.IsSolvable G → FewCoprime G q)
    (htest : ∀ r ∈ socleFactoredDivisors a, primeSylowIncidenceConditions 3 n p r →
      ∀ t ∈ socleFactoredDivisors (p - 1), ¬ RealizedChoice n p r t q) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  classical
  change (classesWith (fun G => IsSimpleGroup G) n).ncard = 0
  rw [Set.ncard_eq_zero (classesWith_finite _ _)]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨G, ⟨hG, hi⟩, rfl⟩
  let : IsSimpleGroup G := hi
  let : Fact p.Prime := ⟨hp⟩
  let : Fintype G := Fintype.ofFinite G
  have hns : ¬ Group.IsSolvable G := by
    intro h
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
    have hd := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ h₂)
    rw [hG] at hd
    omega
  let P : Sylow p G := default
  obtain ⟨_, r, hr, hcond, t, ht, hc, _⟩ :=
    actual_choice hn h₂ he hna hG hns P (hfew G hG hns)
  exact htest r hr hcond t ht hc

/-- A single prime suffices if no Sylow count allows a character row. -/
theorem simple_zero_of_character_test {n p a : ℕ} (hp : p.Prime)
    (hn : 2 < n) (h₂ : 2 ∣ n) (he : n = p * a) (hna : ¬ p ∣ a)
    (htest : ∀ r ∈ socleFactoredDivisors a, primeSylowIncidenceConditions 3 n p r →
      ∀ t ∈ socleFactoredDivisors (p - 1), ¬ characterChoice n p r t 1 0) :
    gWith (fun G => IsSimpleGroup G) n = 0 :=
  simple_zero_of_few (q := 1) hp hn h₂ he hna (by intro G _ _ _ _ _; exact few_one G)
    (fun r hr hi t ht h => htest r hr hi t ht (realized_choice h))

/-- The test for a second prime forces self-centralization. Its bound on
coprime degrees applies to the exceptional entries at the first prime. -/
theorem simple_zero_of_two_character_tests {n p a q b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hn : 2 < n) (h₂ : 2 ∣ n) (he : n = p * a) (hna : ¬ p ∣ a)
    (he' : n = q * b) (hnb : ¬ q ∣ b)
    (hsmall : ∀ r ∈ socleFactoredDivisors b, primeSylowIncidenceConditions 3 n q r →
      ∀ t ∈ socleFactoredDivisors (q - 1), characterChoice n q r t 1 0 → n / r / (q * t) = 1)
    (htest : ∀ r ∈ socleFactoredDivisors a, primeSylowIncidenceConditions 3 n p r →
      ∀ t ∈ socleFactoredDivisors (p - 1), ¬ characterChoice n p r t q 0) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  refine simple_zero_of_few (q := q) hp hn h₂ he hna ?_
    (fun r hr hi t ht h => htest r hr hi t ht (realized_choice h))
  intro G _ _ _ hG hns
  let : Fact q.Prime := ⟨hq⟩
  let Q : Sylow q G := default
  obtain ⟨hQ, r, hr, hcond, t, ht, hc, hC⟩ :=
    actual_choice hn h₂ he' hnb hG hns Q (few_one G)
  rw [hsmall r hr hcond t ht (realized_choice hc), mul_one] at hC
  exact nonprincipal_prime_to_degree_bound Q hQ hC

/-- If avoiding either of two degrees makes the character search fail, an
involution in the centralizer complement must allow both degrees at once. -/
theorem simple_zero_of_incompatible_values {n p a d e : ℕ} (hp : p.Prime)
    (hn : 2 < n) (h₂ : 2 ∣ n) (he : n = p * a) (hna : ¬ p ∣ a)
    (htest : ∀ r ∈ socleFactoredDivisors a, primeSylowIncidenceConditions 3 n p r →
      ∀ t ∈ socleFactoredDivisors (p - 1), characterChoice n p r t 1 0 →
        2 ∣ n / r / (p * t) ∧ ¬ characterChoice n p r t 1 d ∧ ¬ characterChoice n p r t 1 e)
    (hbad : ∀ u ∈ socleFactoredDivisors n, InvolutionValue n p u d → ¬ InvolutionValue n p u e) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  apply simple_zero_of_few (q := 1) hp hn h₂ he hna (by intro G _ _ _ _ _; exact few_one G)
  intro r hr hi t ht h
  obtain ⟨heven, hd, he⟩ := htest r hr hi t ht (realized_choice h)
  obtain ⟨u, hu, hc⟩ := h
  rw [socleFactoredDivisors_eq] at hbad
  apply hbad u hu
  · exact Classical.byContradiction fun h => hd (hc d (Or.inr ⟨heven, h⟩))
  · exact Classical.byContradiction fun h => he (hc e (Or.inr ⟨heven, h⟩))

end Erdos1160.SeedFifteen
