module

public import Erdos1160.SeedThirteenEvenLedgerOrders
public import Erdos1160.SingleSimpleSocleTerminal
import all Erdos1160.SeedThirteenPrimeSocleCost
import Erdos1160.Order2464And3432Solvable
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.SolvableRadicalChiefFactorFiniteCount

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def properTerminalCap : ℕ → ℕ
  | 60 => 1
  | 120 => 1
  | 168 => 1400
  | 180 => 201
  | 240 => 136
  | 300 => 157697
  | 336 => 93864
  | 360 => 252000
  | 420 => 1740
  | 480 => 139264
  | 504 => 873880
  | 540 => 57731100
  | 600 => 745800
  | 612 => 10322248
  | 660 => 80
  | 672 => 233897440
  | 720 => 787944177
  | 756 => 56052
  | 760 => 1600
  | 780 => 47595033716
  | 840 => 12352
  | 900 => 2842500
  | 960 => 4585910272
  | 1008 => 451524544
  | 1020 => 47595033716
  | 1040 => 0
  | 1080 => 5038478449896
  | 1092 => 372
  | 1140 => 20892
  | 1176 => 2378405568
  | 1200 => 63420074160
  | 1224 => 83266512
  | 1232 => 1120
  | 1260 => 36180
  | 1320 => 479001600
  | 1344 => 19321873413612
  | 1400 => 408944666
  | 1404 => 5175012
  | 1440 => 1297294411136
  | 1500 => 1462097920000
  | 1512 => 44998363226880
  | 1560 => 5760
  | 1575 => 8100
  | 1620 => 168634534392
  | 1680 => 32563787904
  | 1716 => 12936
  | 1764 => 32920473700
  | 1800 => 513352800
  | 1920 => 3616362463232
  | 1980 => 99540
  | 2016 => 2514758205440
  | 2040 => 5174774
  | 2080 => 905674224786
  | 2100 => 1
  | 2160 => 8991025766553600000
  | 2200 => 0
  | 2268 => 12451283811325359000
  | 2280 => 4608
  | 2340 => 940573056295592
  | 2352 => 536876928
  | 2400 => 52594483200
  | 2448 => 5329056896
  | 2464 => 0
  | 2520 => 45115325229837292975
  | 2640 => 33457107664
  | 2688 => 64664738052206876735
  | 2700 => 7322400
  | 2800 => 270064312619
  | 2808 => 0
  | 2880 => 646842111371968512
  | 2940 => 176460
  | 2976 => 285702681600
  | 3000 => 675039000
  | 3024 => 17417532568633344000
  | 3120 => 4154880
  | 3150 => 13585558359064
  | 3168 => 0
  | 3240 => 29384790574825800
  | 3300 => 552000
  | 3360 => 2348752456704
  | 3420 => 711374856199236
  | 3432 => 0
  | 3444 => 0
  | 3528 => 3241103040
  | 3600 => 1
  | 3648 => 0
  | 3744 => 0
  | 3780 => 1529280
  | 3900 => 120849666
  | 3960 => 11586954240
  | 4032 => 2229598103801993856
  | 4080 => 20922789899408
  | _ => 0

theorem properTerminal_le_all (d : ℕ) :
    gWith (fun E => solvableRadical E = ⊥) d ≤ g d :=
  Set.ncard_le_ncard (Set.image_mono fun _ hE => hE.1) (classes_finite d)

theorem properTerminal_le_nonsolvable {d : ℕ} (hd : 1 < d) :
    gWith (fun E => solvableRadical E = ⊥) d ≤ gWith (fun G => ¬ Group.IsSolvable G) d :=
  Higman.gWith_le_of_order_cover fun _ hG hR => nonsolvable_of_radical_free (hG ▸ hd) hR

theorem evenFixed_radical_free_zero {d : ℕ} (hd : d ∈ cumulativeTwelveElevenFixedOrders) (hl : 1 < d) :
    gWith (fun E => solvableRadical E = ⊥) d ≤ 0 := by
  apply (properTerminal_le_nonsolvable hl).trans
  have he : {G : FiniteGrp.{0} | Nat.card G = d ∧ ¬ Group.IsSolvable G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hns⟩
    exact hns (isSolvable_of_dvd_cumulativeTwelveElevenFixedOrder hd G (hG ▸ dvd_rfl))
  simp [gWith, he]

/-- Count the proper radical quotients and retain the radical-free count at the original order. -/
theorem nonsolvable_le_radical_free_add_proper_lifts {n fuel : ℕ} (hn : 0 < n)
    (D : Finset ℕ) (hnD : n ∉ D)
    (hcov : ∀ d ∈ socleFactoredDivisors n, d ≠ n → d ∈ D ∨ excludedDivisorsCertificate d)
    (hc : ∀ d ∈ D, gWith (fun G => solvableRadical G = ⊥) d ≤ properTerminalCap d)
    (hu : ∀ d ∈ D, n ≤ 2 ^ fuel * d) :
    gWith (fun G => ¬ Group.IsSolvable G) n ≤ gWith (fun G => solvableRadical G = ⊥) n +
      ∑ d ∈ D, properTerminalCap d * refinedRadicalChiefLiftMultiplier d fuel n := by
  classical
  let U := insert n D
  have ht (G : FiniteGrp.{0}) (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G) :
      Nat.card (G ⧸ solvableRadical G) ∈ U := by
    let R := solvableRadical G
    let Q := FiniteGrp.of (G ⧸ R)
    have hd : Nat.card Q ∣ n := hG ▸ R.card_quotient_dvd_card
    by_cases he : Nat.card Q = n
    · exact mem_insert.mpr (Or.inl he)
    rcases hcov _ (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩) he with h | hs
    · exact mem_insert_of_mem h
    have hsol : Group.IsSolvable Q := by
      apply isSolvable_of_simple_divisor_orders (n := Nat.card Q) _ Q rfl
      intro H hH hi
      let : IsSimpleGroup H := hi
      by_contra hnon
      have hh := hs _ (socleFactoredDivisors_eq (Nat.card Q) ▸ Nat.mem_divisors.mpr ⟨hH, Nat.card_pos.ne'⟩)
      obtain h | ⟨a, ha, h⟩ | ⟨p, hp, h⟩ := hh
      · exact hnon (isSolvable_of_primeFactors_card_le_two H h)
      · exact hnon (isSolvable_of_dvd_cumulativeTwelveSimpleDivisorOrder ha H h)
      · obtain ⟨r, hr, hc⟩ := (sylowNecessary_of_simple H hnon).2.2 p hp
        apply h r
        · simpa only [socleFactoredDivisors_eq, Nat.primeFactorsList_count_eq] using hr
        · simpa only [Nat.primeFactorsList_count_eq] using hc
    let : Group.IsSolvable (G ⧸ R) := hsol
    exact (hns (Group.isSolvable_of_subgroup_quotient R)).elim
  have h := Higman.gWith_le_sum_of_order_cover (n := n) (P := fun G => ¬ Group.IsSolvable G)
    (fun i : U => HasSolvableRadicalQuotientOrder i.val)
    (fun G hG hns => ⟨⟨_, ht G hG hns⟩, rfl⟩)
  rw [sum_coe_sort U (fun d => gWith (HasSolvableRadicalQuotientOrder d) n)] at h
  change _ ≤ ∑ d ∈ insert n D, gWith (HasSolvableRadicalQuotientOrder d) n at h
  rw [sum_insert hnD, gWith_radical_quotient_order_self] at h
  refine h.trans (Nat.add_le_add_left (sum_le_sum fun d hd => ?_) _)
  have h' := gWith_radical_quotient_le_chief_lift_multiplier refinedRadicalChiefActionCount
    d fuel n (refined_radical_chief_factor_bounds _) hn (hu d hd)
  rw [gWith_radical_quotient_order_self] at h'
  exact h'.trans (Nat.mul_le_mul_right _ (hc d hd))

end Erdos1160.SeedThirteen
