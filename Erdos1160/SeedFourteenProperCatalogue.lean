module

public import Erdos1160.ProperSimpleFactorReduction
public import Erdos1160.SeedFourteenCoprimeSocleRows
import all Erdos1160.SeedFourteenSmallSocleRows
import all Erdos1160.SeedFourteenAffineSocleRows
import all Erdos1160.SeedThirteenPrimeSocleCost
import Erdos1160.Order4960And6072SimpleCount
import Erdos1160.Order6888SimpleCount
import Erdos1160.SeedThirteenSharedSylowRows
import Erdos1160.SeedThirteenPrimeDegreeRows
import Erdos1160.SeedThirteenRepeatedCycleRows
import all Erdos1160.SeedThirteenInverseFusionRows
import all Erdos1160.SeedFourteenExcludedSylowRows
import Erdos1160.Order3080NormalPrimes
import Erdos1160.Order2400SimpleDivisors
import Erdos1160.Order2940SimpleDivisors
import Erdos1160.Order3780SimpleDivisors
import Erdos1160.Order3600Simple
import Erdos1160.Order3528SimpleDivisors
import Erdos1160.Order1260SimpleDivisors
import Erdos1160.Order2700SimpleDivisors
import Erdos1160.Order2880RadicalQuotients
import Erdos1160.Order2976NonsolvableCount
import Erdos1160.Order3420NonsolvableCount
import Erdos1160.SeedThirteenAffineNonsolvableCounts
import Erdos1160.SeedThirteenNormalizerIncidenceRows

public section

open Finset Erdos1160.SeedThirteen
namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private noncomputable def catalogueOrders : Finset ℕ := properSimpleFactorOrders ∪ simpleSocleOrders ∪ affineOrders ∪ {4960,6072,6888}

private noncomputable def catalogueAut (s : ℕ) : ℕ :=
  if s = 4960 then 29760 else
  if s = 6072 then 12144 else
  if s = 6888 then 68880 else
  if s ∈ affineOrders then affineAut s else
  if s ∈ simpleSocleOrders then simpleAutMultiple s else properSimpleAutCap s

private noncomputable def catalogueCap (s : ℕ) : ℕ :=
  if s = 4960 then 191898783962510625 else
  if s = 6072 then 316234143225 else
  if s = 6888 then 24961276182528000 else
  if s ∈ affineOrders then affineCap s else
  if s ∈ primeSocleTerminals then primeSocleTerminalCap s else properSimpleFactorCap s

private theorem catalogueAut_le (H : FiniteGrp.{0}) (hi : IsSimpleGroup H)
    (hna : ¬ IsMulCommutative H) (hm : Nat.card H ∈ catalogueOrders) :
    Nat.card (MulAut H) ≤ catalogueAut (Nat.card H) := by
  let : IsSimpleGroup H := hi
  by_cases he4960 : Nat.card H = 4960
  · have h' := card_mulAut_dvd_of_prime_successor_test (p := 31) (k := 160) (by decide) he4960
      (by decide) (by decide) (by decide +kernel)
    rw [he4960]
    exact Nat.le_of_dvd (by decide) h'
  by_cases he6072 : Nat.card H = 6072
  · have h' := card_mulAut_dvd_of_prime_successor_test (p := 23) (k := 264) (by decide) he6072
      (by decide) (by decide) (by decide +kernel)
    rw [he6072]
    exact Nat.le_of_dvd (by decide) h'
  by_cases he6888 : Nat.card H = 6888
  · have h' := card_mulAut_dvd_of_prime_successor_test (p := 41) (k := 168) (by decide) he6888
      (by decide) (by decide) (by decide +kernel)
    rw [he6888]
    exact Nat.le_of_dvd (by decide) h'
  by_cases h : Nat.card H ∈ affineOrders
  · rw [catalogueAut,ite_eq_right he4960,ite_eq_right he6072,ite_eq_right he6888,ite_eq_left h]
    have hp : ∀ s ∈ affineOrders, 0 < affineAut s := by decide +kernel
    exact Nat.le_of_dvd (hp _ h) (affineAut_dvd H h)
  by_cases h' : Nat.card H ∈ simpleSocleOrders
  · rw [catalogueAut,ite_eq_right he4960,ite_eq_right he6072,ite_eq_right he6888,ite_eq_right h,ite_eq_left h']
    have hp : ∀ s ∈ simpleSocleOrders, 0 < simpleAutMultiple s := by decide +kernel
    exact Nat.le_of_dvd (hp _ h') (simpleAutMultiple_dvd_bound H h')
  rw [catalogueAut,ite_eq_right he4960,ite_eq_right he6072,ite_eq_right he6888,ite_eq_right h,ite_eq_right h']
  exact properSimpleAutCap_sound H hi hna (by simpa [catalogueOrders,he4960,he6072,he6888,h,h'] using hm)

private theorem catalogueCap_le {s : ℕ} (hs : s ∈ catalogueOrders) :
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ catalogueCap s := by
  by_cases he4960 : s = 4960
  · subst s
    exact (Higman.gWith_le_of_order_cover (fun _ _ hh => hh.1)).trans gWith_order4960_simple_le
  by_cases he6072 : s = 6072
  · subst s
    exact (Higman.gWith_le_of_order_cover (fun _ _ hh => hh.1)).trans gWith_order6072_simple_le
  by_cases he6888 : s = 6888
  · subst s
    exact (Higman.gWith_le_of_order_cover (fun _ _ hh => hh.1)).trans gWith_order6888_simple_le
  by_cases h : s ∈ affineOrders
  · rw [catalogueCap,ite_eq_right he4960,ite_eq_right he6072,ite_eq_right he6888,ite_eq_left h]
    exact (simple_nonabelian_le_radical_free s).trans (affineCap_le (mem_insert_of_mem h))
  by_cases h' : s ∈ primeSocleTerminals
  · rw [catalogueCap,ite_eq_right he4960,ite_eq_right he6072,ite_eq_right he6888,ite_eq_right h,ite_eq_left h']
    exact (simple_nonabelian_le_radical_free s).trans (terminal_le h')
  rw [catalogueCap,ite_eq_right he4960,ite_eq_right he6072,ite_eq_right he6888,ite_eq_right h,ite_eq_right h']
  have hsub : simpleSocleOrders ⊆ primeSocleTerminals := by decide +kernel
  exact properSimpleFactorCap_sound (by simpa [catalogueOrders,he4960,he6072,he6888,h,show s ∉ simpleSocleOrders from fun hh => h' (hsub hh)] using hs)

private noncomputable def catalogueOuters (S : Finset ℕ) (d : ℕ) :=
  ∑ s ∈ S.filter (· ∣ d), catalogueCap s * (catalogueAut s / s) ^ (d/s).primeFactorsList.length

private noncomputable def catalogueRadicalCap (S : Finset ℕ) (d : ℕ) :=
  if d ∈ properTerminalOrders then min (properTerminalCap d) (catalogueOuters S d) else catalogueOuters S d

private noncomputable def catalogueLiftCharge (n fuel : ℕ) (S D : Finset ℕ) :=
  catalogueOuters S n + ∑ d ∈ D, catalogueRadicalCap S d * refinedRadicalChiefLiftMultiplier d fuel n

private abbrev extraExcluded (s : ℕ) : Prop := excludedSocleOrder s ∨
  s ∈ ({4512,4760,5104,5724,7040,7452,4400,4212,5292,7000,4480,6160,7280,3444,2200,4500,6000,7644} : Finset ℕ) ∨ (s ≠ 60 ∧ (s ∣ 1260 ∨ s ∣ 2700 ∨ s ∣ 2400 ∨ s ∣ 2940 ∨ s ∣ 3780)) ∨
  s = 3080 ∨ (s ∣ 3528 ∧ ¬ (s = 168 ∨ s = 504)) ∨
  (s ∣ 3600 ∧ ¬ (s = 60 ∨ s = 360 ∨ s = 720)) ∨ (s ∣ 2880 ∧ s ∉ ({60,360,720} : Finset ℕ))

set_option synthInstance.maxSize 2048 in
private noncomputable def extraDecidable (s : ℕ) : Decidable (extraExcluded s) := by unfold extraExcluded; infer_instance

private theorem extraExcluded_false (H : FiniteGrp.{0}) [IsSimpleGroup H] (hs : ¬ Group.IsSolvable H)
    (hh : extraExcluded (Nat.card H)) : False := by
  rcases hh with h | h | ⟨hne,h | h | h | h | h⟩ | h | ⟨hd,hne⟩ | ⟨hd,hne⟩ | ⟨hd,hne⟩
  · exact excludedSocleOrder_false H hs h
  · simp only [mem_insert,mem_singleton] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact false_of_no_nonsolvable inverseFusion_zero_4512.le H h hs
    · exact false_of_no_nonsolvable inverseFusion_zero_4760.le H h hs
    · exact false_of_no_nonsolvable inverseFusion_zero_5104.le H h hs
    · exact false_of_no_nonsolvable inverseFusion_zero_5724.le H h hs
    · exact false_of_no_nonsolvable inverseFusion_zero_7040.le H h hs
    · exact false_of_no_nonsolvable inverseFusion_zero_7452.le H h hs
    · exact false_of_no_nonsolvable gWith_order4400_nonsolvable_eq_zero.le H h hs
    · exact false_of_no_nonsolvable gWith_order4212_nonsolvable_eq_zero.le H h hs
    · exact false_of_no_nonsolvable gWith_order5292_nonsolvable_eq_zero.le H h hs
    · exact false_of_no_nonsolvable gWith_order7000_nonsolvable_eq_zero.le H h hs
    · exact false_of_no_nonsolvable incidence_nonsolvable_4480 H h hs
    · exact false_of_no_nonsolvable repeatedCycle_nonsolvable_6160 H h hs
    · exact false_of_no_nonsolvable repeatedCycle_nonsolvable_7280 H h hs
    · exact hs (isSolvable_of_card_dvd_order3444 H (h ▸ dvd_rfl))
    · exact hs (isSolvable_of_card_dvd_order2200 H (h ▸ dvd_rfl))
    · have hc := simple_nonabelian_le_radical_free 4500
      rw [radical_free_order4500_eq_zero] at hc
      have hm : cls H ∈ classesWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) 4500 :=
        ⟨H,⟨h,inferInstance,fun hna => hs (IsSimpleGroup.comm_iff_isSolvable.mp (isMulCommutative_iff.mp hna))⟩,rfl⟩
      exact (not_lt_of_ge hc) ((Set.ncard_pos (classesWith_finite _ _)).mpr ⟨_,hm⟩)
    · have hc := simple_nonabelian_le_radical_free 6000
      rw [radical_free_order6000_eq_zero] at hc
      have hm : cls H ∈ classesWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) 6000 :=
        ⟨H,⟨h,inferInstance,fun hna => hs (IsSimpleGroup.comm_iff_isSolvable.mp (isMulCommutative_iff.mp hna))⟩,rfl⟩
      exact (not_lt_of_ge hc) ((Set.ncard_pos (classesWith_finite _ _)).mpr ⟨_,hm⟩)
    · have hc := simple_nonabelian_le_radical_free 7644
      rw [radical_free_order7644_eq_zero] at hc
      have hm : cls H ∈ classesWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) 7644 :=
        ⟨H,⟨h,inferInstance,fun hna => hs (IsSimpleGroup.comm_iff_isSolvable.mp (isMulCommutative_iff.mp hna))⟩,rfl⟩
      exact (not_lt_of_ge hc) ((Set.ncard_pos (classesWith_finite _ _)).mpr ⟨_,hm⟩)
  · exact hne (card_eq_sixty_of_simple_dvd_1260 hs h)
  · exact hne (card_eq_sixty_of_simple_dvd_2700 H hs h)
  · exact hne (card_eq_sixty_of_simple_dvd_2400 H hs h)
  · exact hne (card_eq_sixty_of_simple_dvd_2940 hs h)
  · exact hne (card_eq_sixty_of_simple_dvd_3780 H hs h)
  · rcases order3080_normal_seven_or_eleven_or_five H h with ⟨K,_,hk⟩ | ⟨K,_,hk⟩ | ⟨K,_,hk⟩ <;>
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with hb | ht
    all_goals first | rw [hb,Subgroup.card_bot] at hk; contradiction | rw [ht,Subgroup.card_top,h] at hk; contradiction
  · exact hne (card_cases_of_simple_dvd_3528 H hs hd)
  · exact hne (card_cases_of_simple_dvd_3600 H hs hd)
  · exact hne (card_cases_of_simple_dvd_2880 H hs hd)

private theorem nonsolvable_le_simple_add_catalogue {n fuel : ℕ} (hn : 1 < n) (S D : Finset ℕ)
    (hS : S ⊆ catalogueOrders) (hsn : ∀ s ∈ S, s ∣ n ∧ s ≠ n)
    (hclass : ∀ m ∈ socleFactoredDivisors n, m = n ∨ m ∈ S ∨ extraExcluded m)
    (hpair : ∀ a ∈ insert n S, ∀ b ∈ insert n S, ¬ a * b ∣ n)
    (hD : ∀ d ∈ socleFactoredDivisors n, d ≠ n → (∃ s ∈ S, s ∣ d) → d ∈ D)
    (hdn : ∀ d ∈ D, d ∣ n ∧ 1 < d ∧ d ≠ n ∧ n ≤ 2^fuel*d) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤
      gWith (fun G => IsSimpleGroup G) n + catalogueLiftCharge n fuel S D := by
  classical
  have hn0 : 0 < n := by omega
  have hc (H : FiniteGrp.{0}) (hi : IsSimpleGroup H) (hns : ¬ Group.IsSolvable H)
      (hd : Nat.card H ∣ n) : Nat.card H = n ∨ Nat.card H ∈ S := by
    let : IsSimpleGroup H := hi
    have hh := hclass _ (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd,hn0.ne'⟩)
    exact hh.imp_right (fun h => h.resolve_right (extraExcluded_false H hns))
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

end Erdos1160.SeedFourteen
