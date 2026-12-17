module

public import Erdos1160.ComplementTest
public import Erdos1160.UniquePrime
import all Erdos1160.PrimeSylowNormalizerIncidence

/-!
# The Sylow normalizers at order 23520

The character column at three forces a centralizer complement of
order 35 or 140. Its unique subgroup of order five is a Sylow subgroup
of the whole group. Its normalizer must contain the normalizer at three.
The two normalizer orders cannot have the required ratio.
-/

@[expose] public section

open Subgroup Finset Erdos1160.CharacterRows Erdos1160.SeedThirteen

namespace Erdos1160.SeedFifteen

local instance order23520CharactersPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance order23520CharactersPrime5 : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem relative_index {G : Type} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) (M : Subgroup G) (hle : normalizer (P : Set G) ≤ M) :
    Nat.card (normalizer (P : Set G)) ∣ Nat.card M ∧
      Nat.card M / Nat.card (normalizer (P : Set G)) ≡ 1 [MOD p] := by
  have hP : P.toSubgroup ≤ M := le_normalizer.trans hle
  let Q := P.subtype hP
  have he : normalizer (Q : Set M) = (normalizer (P : Set G)).subgroupOf M :=
    (subgroupOf_normalizer_eq hP).symm
  have h := card_sylow_modEq_one p M
  rw [Q.card_eq_index_normalizer, he, index_eq_card_div,
    Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv] at h
  exact ⟨card_dvd_of_le hle, h⟩

private theorem five_normalizer {G : Type} [Group G] [Fintype G]
    (hG : Nat.card G = 23520) (K N : Subgroup G)
    (hN : ∀ g ∈ N, ∀ x ∈ K, g * x * g⁻¹ ∈ K)
    (hk : Nat.card K = 35 ∨ Nat.card K = 140) :
    ∃ Q : Sylow 5 G, N ≤ normalizer (Q : Set G) := by
  have hu : ∃ R : Subgroup G, Nat.card R = 5 ∧ N ≤ normalizer (R : Set G) := by
    rcases hk with he | he
    · exact UniquePrime.normalized_subgroup (p := 5) (a := 7) N K he (by decide) (by decide)
        (fun g hg x hx _ => hN g hg x hx)
    · exact UniquePrime.normalized_subgroup (p := 5) (a := 28) N K he (by decide) (by decide)
        (fun g hg x hx _ => hN g hg x hx)
  obtain ⟨R, hr, hn⟩ := hu
  obtain ⟨Q, hQ⟩ := (IsPGroup.of_card (show Nat.card R = 5 ^ 1 from hr)).exists_le_sylow
  have hc : Nat.card Q = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 4704) hG (by decide)).1
  have he := eq_of_le_of_card_ge hQ (hr.symm ▸ hc.le : Nat.card Q ≤ Nat.card R)
  subst R
  exact ⟨Q, hn⟩

set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

private def complements : Finset ℕ := {2, 5, 8, 14, 20, 35, 56, 80, 98, 140}

private theorem full_three : FullFusion 23520 3 7840 complements := by decide +kernel

private theorem complement_check : ∀ c ∈ complements, complementTest 23520 3 c = true →
    c = 35 ∨ c = 140 := by decide +kernel

private theorem ratio_check : ∀ r ∈ socleFactoredDivisors 4704,
    primeSylowIncidenceConditions 3 23520 5 r → ∀ c ∈ ({35, 140} : Finset ℕ),
      3 * c * 2 ∣ 23520 / r → ¬ 23520 / r / (3 * c * 2) ≡ 1 [MOD 3] := by decide +kernel

theorem simple_23520_eq_zero : gWith (fun G => IsSimpleGroup G) 23520 = 0 := by
  classical
  apply simple_count_zero_of_false (by decide) (by decide)
  intro G _ _ _ hG hns
  obtain ⟨P, hP, c, hc, htest, hC, hn⟩ := exists_complement_test (by decide)
    (by decide) (by decide) (by decide) rfl (by decide) full_three (by decide) hG hns
  obtain ⟨K, _, hK, _, hNK⟩ := prime_centralizer_complement P.toSubgroup hP P.not_dvd_index
  have he := Nat.eq_of_mul_eq_mul_left (show 0 < 3 by decide) (hK.symm.trans hC)
  have hchoice := complement_check c hc htest
  obtain ⟨Q, hle⟩ := five_normalizer hG K (normalizer (P : Set G)) hNK (he ▸ hchoice)
  obtain ⟨_, hM, hr, hcond⟩ := actual_incidence_conditions (a := 4704) 3 (by decide)
    hG rfl (by decide) hns Q
  obtain ⟨hd, hr'⟩ := relative_index P _ hle
  rw [hn, hM] at hd hr'
  rw [← socleFactoredDivisors_eq] at hr
  exact ratio_check _ hr hcond c (by simpa using hchoice) hd hr'

end Erdos1160.SeedFifteen
