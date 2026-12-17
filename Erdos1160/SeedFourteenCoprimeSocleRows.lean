module

public import Erdos1160.SeedFourteenAffineSocleRows
import all Erdos1160.SeedFourteenAffineSocleRows
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedThirteenPrimeSocleCost
import Erdos1160.CoprimeSylowAutomorphismProduct
import Erdos1160.Order720Count
import Erdos1160.OrderOneThousandEight
import Erdos1160.SeedThirteenAffineNonsolvableCounts

public section

open Finset Erdos1160.SeedThirteen
namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem coprime_no_aut {G : Type} [Group G] [Finite G] {p m : ℕ} [Fact p.Prime]
    (hm : Nat.card G = m) (hp : ¬ p ∣ m)
    (ht : (∏ q ∈ m.primeFactors, sylowLinearBound p q (m.factorization q)) = 1) :
    ¬ p ∣ Nat.card (MulAut G) := by
  let S : Sylow p (MulAut G) := default
  have h := card_sylow_mulAut_le_prod_linear_of_not_dvd_card (hm.symm ▸ hp) S
  rw [hm,ht] at h
  have he : Nat.card S = 1 := by have := Nat.card_pos (α := S); omega
  have hidx := S.card_mul_index
  rw [he,one_mul] at hidx
  exact hidx ▸ S.not_dvd_index

theorem single_socle_terminal_of_aut_divisor {n : ℕ} {S : Finset ℕ} {D : Finset ℕ}
    (hclass : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ Group.IsSolvable H →
      Nat.card H ∣ n → Nat.card H ∈ S)
    (haut : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → Nat.card H ∈ S →
      ∀ d, d ∣ n → Nat.card H ∣ d → d ∣ Nat.card (MulAut H) → d ∈ D)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, ¬ a * b ∣ n)
    (G : FiniteGrp.{0}) (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G) :
    Nat.card (G ⧸ solvableRadical G) ∈ D := by
  classical
  let R := solvableRadical G
  let Q := FiniteGrp.of (G ⧸ R)
  have hdiv : Nat.card Q ∣ n := hG ▸ R.card_quotient_dvd_card
  have hnon : 1 < Nat.card Q := by
    by_contra! hh
    let : Subsingleton (G ⧸ R) := Finite.card_le_one_iff_subsingleton.mp hh
    exact hns (Group.isSolvable_of_subgroup_quotient R)
  have hbot := quotient_solvableRadical_no_solvable_normal_subgroup G
  obtain ⟨k, s, hz, _, _, hprod, F, hF, _, ⟨e⟩⟩ :=
    exists_nonabelian_simple_socle_profile Q hbot
  have hs (i : Fin k) : s i ∈ S := by
    obtain ⟨hc, hi, hna⟩ := hF i
    let : IsSimpleGroup (F i) := hi
    have hns' : ¬ Group.IsSolvable (F i) := fun h => hna ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr h⟩⟩
    rw [← hc]
    exact hclass _ hi hns' (hc ▸ (dvd_prod_of_mem s (mem_univ i)).trans (hprod.trans hdiv))
  have hk : k = 1 := by
    have hk0 : k ≠ 0 := fun he => (by omega : Nat.card Q ≠ 1) (hz.mp he)
    by_contra he
    let i : Fin k := ⟨0, by omega⟩
    let j : Fin k := ⟨1, by omega⟩
    have hne : i ≠ j := fun hh => (by decide : 0 ≠ 1) (congrArg Fin.val hh)
    have hd := prod_dvd_prod_of_subset ({i, j} : Finset (Fin k)) univ s (subset_univ _)
    rw [prod_pair hne] at hd
    exact hpair _ (hs i) _ (hs j) (hd.trans (hprod.trans hdiv))
  subst k
  let eS := e.trans (MulEquiv.piUnique _)
  let f := (MulAut.congr eS).toMonoidHom.comp (MulAut.conjNormal (H := socle Q))
  have hf := (MulAut.congr eS).injective.comp (socle_conjugation_injective_of_radical_free hbot)
  have hm : Nat.card (F 0) ∈ S := (hF 0).1.symm ▸ hs 0
  apply haut (F 0) (hF 0).2.1 hm _ hdiv
  · rw [(hF 0).1]
    exact (dvd_prod_of_mem s (mem_univ 0)).trans hprod
  · exact Subgroup.card_dvd_of_injective f hf

private def numericalAut (s : ℕ) : ℕ :=
  if s = 720 ∨ s = 1008 then s else if s = 6840 ∨ s = 3420 then 6840 else simpleAutMultiple s

private def coprimeCap (d : ℕ) : ℕ :=
  if d = 720 then 787944177 else if d = 1008 then 451524544 else
  if d = 6840 then 7113748664442000 else affineCap d

private theorem coprimeCap_le {d : ℕ} (hd : d ∈ ({720,1008,3420,6840} : Finset ℕ) ∨ d ∈ primeSocleTerminals) :
    gWith (fun G => solvableRadical G = ⊥) d ≤ coprimeCap d := by
  have hg : gWith (fun G => solvableRadical G = ⊥) d ≤ g d :=
    Set.ncard_le_ncard (Set.image_mono fun _ hE => hE.1) (classes_finite d)
  by_cases h : d = 720
  · subst d; exact hg.trans g_order720_le
  by_cases h' : d = 1008
  · subst d; exact hg.trans g_one_thousand_eight_le
  by_cases h₃ : d = 6840
  · subst d
    exact (Higman.gWith_le_of_order_cover fun G hG hR => nonsolvable_of_radical_free
      (hG ▸ (by decide : 1 < 6840)) hR).trans gWith_order6840_nonsolvable_le
  by_cases h₄ : d = 3420
  · subst d; exact affineCap_le (d := 3420) (by decide +kernel)
  have hd' : d ∈ primeSocleTerminals := hd.resolve_left (by simp_all)
  have hf : affineCap d = primeSocleTerminalCap d := by
    have hx : d ≠ 2976 ∧ d ≠ 4896 ∧ d ≠ 5952 ∧ d ≠ 7080 := by
      exact (by decide +kernel : ∀ t ∈ primeSocleTerminals, t ≠ 2976 ∧ t ≠ 4896 ∧ t ≠ 5952 ∧ t ≠ 7080) _ hd'
    unfold affineCap
    split <;> simp_all
  simpa [coprimeCap,h,h',h₃,hf] using terminal_le hd'

private theorem coprime_socle_row {n B : ℕ} (hn : 0 < n) (S D : Finset ℕ)
    (hdiv : ∀ m ∈ socleFactoredDivisors n, m ∈ S ∨ excludedSocleOrder m)
    (hS : ∀ s ∈ S, s ∈ ({720,1008,3420,6840} : Finset ℕ) ∨ s ∈ simpleSocleOrders)
    (hpair : ∀ a ∈ S, ∀ b ∈ S, ¬ a * b ∣ n)
    (ht : ∀ s ∈ S, ∀ d ∈ socleFactoredDivisors (n.gcd (numericalAut s)), s ∣ d → d ∈ D)
    (hD : ∀ d ∈ D, d ∈ ({720,1008,3420,6840} : Finset ℕ) ∨ d ∈ primeSocleTerminals)
    (h720 : 720 ∈ S → n = 19 * 720) (h1008 : 1008 ∈ S → n = 13 * 1008)
    (fuel : ℕ) (hu : ∀ d ∈ D, n ≤ 2 ^ fuel * d)
    (hc : ∑ d ∈ D, coprimeCap d * refinedRadicalChiefLiftMultiplier d fuel n = B) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ B := by
  refine (nonsolvable_le_sum_of_radical_quotient_cost hn D coprimeCap ?_
    (fun d hd => coprimeCap_le (hD d hd)) hu).trans_eq hc
  intro G hG hns
  have hclass (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hs : ¬ Group.IsSolvable H)
      (hd : Nat.card H ∣ n) : Nat.card H ∈ S := by
    let : IsSimpleGroup H := hi
    exact (hdiv _ (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩)).resolve_right
      (excludedSocleOrder_false H hs)
  apply single_socle_terminal_of_aut_divisor hclass _ hpair G hG hns
  intro H hsimple hs d hq hd ha
  let : IsSimpleGroup H := hsimple
  have hnum : d ∣ numericalAut (Nat.card H) := by
    by_cases h : Nat.card H = 720
    · let : Fact (Nat.Prime 19) := ⟨by decide⟩
      have hc := coprime_no_aut (p := 19) h (by decide) (by decide +kernel)
      have hp : ¬ 19 ∣ d := fun hh => hc (hh.trans ha)
      rw [h]
      exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 19)).mpr hp).symm.dvd_of_dvd_mul_left
        (h720 (h ▸ hs) ▸ hq)
    by_cases h' : Nat.card H = 1008
    · let : Fact (Nat.Prime 13) := ⟨by decide⟩
      have hc := coprime_no_aut (p := 13) h' (by decide) (by decide +kernel)
      have hp : ¬ 13 ∣ d := fun hh => hc (hh.trans ha)
      rw [h']
      exact ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 13)).mpr hp).symm.dvd_of_dvd_mul_left
        (h1008 (h' ▸ hs) ▸ hq)
    by_cases h₃ : Nat.card H = 6840
    · rw [h₃]
      exact ha.trans (card_mulAut_dvd_of_prime_successor_test (p := 19) (k := 360) (by decide) h₃
        (by decide) (by decide) (by decide +kernel))
    by_cases h₄ : Nat.card H = 3420
    · rw [h₄]
      exact ha.trans (card_mulAut_dvd_of_prime_successor_test (p := 19) (k := 180) (by decide) h₄
        (by decide) (by decide) (by decide +kernel))
    have hh := (hS _ hs).resolve_left (by simp_all)
    simpa [numericalAut,h,h',h₃,h₄] using ha.trans (simpleAutMultiple_dvd_bound H hh)
  exact ht _ hs _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr
    ⟨Nat.dvd_gcd hq hnum,(Nat.gcd_pos_of_pos_left _ hn).ne'⟩) hd

theorem nonsolvable_coprime_13104 : gWith (fun G => ¬ Group.IsSolvable G) 13104 ≤ 742176211968 :=
  coprime_socle_row (by decide) {168,336,504,1008,1092,2184} {168,336,504,1008,1092,2184}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 7 (by decide +kernel) (by decide +kernel)

theorem nonsolvable_coprime_13680 : gWith (fun G => ¬ Group.IsSolvable G) 13680 ≤ 156525232954014472656 :=
  coprime_socle_row (by decide) {60,360,720,2280,3420,6840} {60,120,360,720,2280,3420,6840}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) 8 (by decide +kernel) (by decide +kernel)

end Erdos1160.SeedFourteen
