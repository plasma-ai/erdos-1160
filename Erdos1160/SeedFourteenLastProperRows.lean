module

public import Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenProperCatalogue
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedFourteenAffineSocleRows
import all Erdos1160.SeedThirteenNormalizerIncidenceRows
import all Erdos1160.CumulativeTwelveSimpleDivisorSolvability
import Erdos1160.Order3696Count
import Erdos1160.Order4928Simple
import Erdos1160.Order5460Simple

public section

open Finset Erdos1160.SeedThirteen
namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

attribute [local instance_reducible] extraDecidable
attribute [local instance] extraDecidable

private theorem nonsolvable_le_simple_add_proved_catalogue {n fuel : ℕ} (hn : 1 < n) (S D : Finset ℕ)
    (hS : S ⊆ catalogueOrders) (hsn : ∀ s ∈ S, s ∣ n ∧ s ≠ n)
    (hc : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ Group.IsSolvable H → Nat.card H ∣ n →
      Nat.card H = n ∨ Nat.card H ∈ S)
    (hpair : ∀ a ∈ insert n S, ∀ b ∈ insert n S, ¬ a * b ∣ n)
    (hD : ∀ d ∈ socleFactoredDivisors n, d ≠ n → (∃ s ∈ S, s ∣ d) → d ∈ D)
    (hdn : ∀ d ∈ D, d ∣ n ∧ 1 < d ∧ d ≠ n ∧ n ≤ 2^fuel*d) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤
      gWith (fun G => IsSimpleGroup G) n + catalogueLiftCharge n fuel S D := by
  classical
  have hn0 : 0 < n := by omega
  have hself : gWith (fun G => solvableRadical G = ⊥) n ≤
      gWith (fun G => IsSimpleGroup G) n + catalogueOuters S n := by
    have hh := radical_free_le_simple_add_proper_socle_cost hn S catalogueAut catalogueCap
      (fun h => (hsn _ h).2 rfl) hc hpair (fun H hi hna h => catalogueAut_le H hi hna (hS h))
      (fun _ h => catalogueCap_le (hS h)) (le_rfl (a := gWith (fun G => IsSimpleGroup G) n))
    simpa only [catalogueOuters, filter_true_of_mem (fun s h => (hsn s h).1)] using hh
  have hproper (d : ℕ) (hd : d ∈ D) : gWith (fun G => solvableRadical G = ⊥) d ≤ catalogueRadicalCap S d := by
    obtain ⟨hdv,hgt,hne,_⟩ := hdn _ hd
    have hh := radical_free_le_single_simple_socle_cost hgt (S.filter (· ∣ d)) catalogueAut catalogueCap
      (fun H hi hns hdiv => mem_filter.mpr ⟨(hc H hi hns (hdiv.trans hdv)).resolve_left
        (fun he => hne (Nat.dvd_antisymm hdv (he ▸ hdiv))),hdiv⟩)
      (fun a ha b hb he => hpair a (mem_insert_of_mem (mem_filter.mp ha).1) b
        (mem_insert_of_mem (mem_filter.mp hb).1) (he.trans hdv))
      (fun H hi hna h => catalogueAut_le H hi hna (hS (mem_filter.mp h).1))
      (fun _ h => catalogueCap_le (hS (mem_filter.mp h).1))
    unfold catalogueRadicalCap
    split
    · exact le_min (properTerminalCap_sound ‹_›) hh
    · exact hh
  let B (d : ℕ) := if d = n then gWith (fun G => IsSimpleGroup G) n + catalogueOuters S n else catalogueRadicalCap S d
  have hcov (G : FiniteGrp.{0}) (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G) :
      Nat.card (G ⧸ solvableRadical G) ∈ insert n D :=
    single_socle_terminal_of_aut_divisor (S := insert n S) (fun H hi hs h => mem_insert.mpr (hc H hi hs h))
      (fun H _ hm d hd hh _ => mem_insert.mpr (by
        by_cases he : d = n
        · exact Or.inl he
        · refine Or.inr (hD _ (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd,hn0.ne'⟩) he ?_)
          exact ⟨_,(mem_insert.mp hm).resolve_left (fun h => he (Nat.dvd_antisymm hd (h ▸ hh))),hh⟩))
      hpair G hG hns
  have hl := nonsolvable_le_sum_of_radical_quotient_cost (fuel := fuel) hn0 (insert n D) B hcov
    (fun d hd => by rcases mem_insert.mp hd with rfl | h
                    · simpa [B] using hself
                    · simpa [B,(hdn _ h).2.2.1] using hproper _ h)
    (fun d hd => by rcases mem_insert.mp hd with rfl | h
                    · exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
                    · exact (hdn _ h).2.2.2)
  rw [sum_insert (fun h => (hdn _ h).2.2.1 rfl)] at hl
  have he : refinedRadicalChiefLiftMultiplier n fuel n = 1 := by
    cases fuel <;> simp [refinedRadicalChiefLiftMultiplier, radicalChiefLiftMultiplier]
  simp only [B,ite_eq_left rfl,he,mul_one] at hl
  unfold catalogueLiftCharge
  rw [← Nat.add_assoc]
  refine hl.trans_eq (congrArg (fun k : ℕ => gWith (fun G => IsSimpleGroup G) n + catalogueOuters S n + k) ?_)
  apply sum_congr rfl
  intro d hd
  simp [(hdn _ hd).2.2.1]

theorem nonsolvable_remaining_proper_14784 :
    gWith (fun G => ¬ Group.IsSolvable G) 14784 ≤ gWith (fun G => IsSimpleGroup G) 14784 + 1363065347897281984 := by
  let S : Finset ℕ := {168, 336, 1344}
  let D : Finset ℕ := {168, 336, 672, 1344, 1848, 3696, 7392}
  have hc (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hs : ¬ Group.IsSolvable H)
      (hd : Nat.card H ∣ 14784) : Nat.card H = 14784 ∨ Nat.card H ∈ S := by
    let : IsSimpleGroup H := hi
    have ht : ∀ m ∈ socleFactoredDivisors 14784, m = 14784 ∨ m ∈ S ∨ m ∈ ({2464, 3696, 4928, 7392} : Finset ℕ) ∨ extraExcluded m := by decide +kernel
    rcases ht _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      simp only [mem_insert, mem_singleton] at h
      rcases h with h | h | h | h
      · exact hs (isSolvable_of_dvd_cumulativeTwelveElevenFixedOrder (n := 2464) (by decide) H (h ▸ dvd_rfl))
      · exact false_of_proper_normal_size (order3696_has_normal_eleven H h) (by decide) (by rw [h]; decide)
      · exact Order4928.false_of_order4928_simple h hs
      · apply false_of_prime_sylow_incidence_test 5 (by decide : 2 < 7392) (by decide : Nat.Prime 3)
          (by decide : Nat.Prime 11) (a := 2464) (b := 672) (by decide) (by decide) (by decide)
          (by decide) (by decide) _ H h hs
        simpa only [incidenceCertificate, socleFactoredDivisors_eq] using
          (by decide +kernel : incidenceCertificate 7392 3 11 2464 672)
    · exact (extraExcluded_false H hs h).elim
  have h := nonsolvable_le_simple_add_proved_catalogue (fuel := 9) (by decide : 1 < 14784) S D
    (by decide +kernel) (by decide +kernel) hc (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 14784 9 S D = 1363065347897281984 by decide +kernel] at h

theorem nonsolvable_remaining_proper_16380 :
    gWith (fun G => ¬ Group.IsSolvable G) 16380 ≤ gWith (fun G => IsSimpleGroup G) 16380 + 34604168 := by
  let S : Finset ℕ := {60, 1092}
  let D : Finset ℕ := {60, 180, 420, 780, 1092, 1260, 2340, 3276, 5460}
  have hc (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hs : ¬ Group.IsSolvable H)
      (hd : Nat.card H ∣ 16380) : Nat.card H = 16380 ∨ Nat.card H ∈ S := by
    let : IsSimpleGroup H := hi
    have ht : ∀ m ∈ socleFactoredDivisors 16380, m = 16380 ∨ m ∈ S ∨ m ∈ ({5460} : Finset ℕ) ∨ extraExcluded m := by decide +kernel
    rcases ht _ (socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨hd, by decide⟩) with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      exact false_of_order5460_simple (mem_singleton.mp h) hs
    · exact (extraExcluded_false H hs h).elim
  have h := nonsolvable_le_simple_add_proved_catalogue (fuel := 9) (by decide : 1 < 16380) S D
    (by decide +kernel) (by decide +kernel) hc (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rwa [show catalogueLiftCharge 16380 9 S D = 34604168 by decide +kernel] at h

end Erdos1160.SeedFourteen
