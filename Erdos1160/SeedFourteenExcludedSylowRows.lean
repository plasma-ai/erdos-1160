module

public import Erdos1160.SeedFourteenInverseFusionRows
public import Erdos1160.SeedFourteenKnownSimpleExclusions
import all Erdos1160.SeedFourteenKnownSimpleExclusions
import all Erdos1160.SeedThirteenInverseFusionRows
import Erdos1160.SeedThirteenRepeatedCycleRows
import Erdos1160.SeedThirteenTransferRows
import Erdos1160.OrderSevenHundredFiftySix
import Erdos1160.Order1040Solvable
import Erdos1160.Order2080Solvable

public section

open Finset
open Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private abbrev excludedProper (m : ℕ) := m ∈ ({612, 756, 1040, 1232, 2080, 4160, 5200, 5236, 5852, 6440} : Finset ℕ) ∨
  impossibleProper m

private theorem false_of_no_nonsolvable {n : ℕ} (hn : gWith (fun G => ¬ Group.IsSolvable G) n ≤ 0)
    (H : FiniteGrp.{0}) (hc : Nat.card H = n) (hs : ¬ Group.IsSolvable H) : False := by
  have hm : cls H ∈ classesWith (fun G => ¬ Group.IsSolvable G) n := ⟨H, ⟨hc, hs⟩, rfl⟩
  exact (not_lt_of_ge hn) ((Set.ncard_pos (classesWith_finite _ _)).mpr ⟨_, hm⟩)

private theorem excludedProper_false (H : FiniteGrp.{0}) [IsSimpleGroup H] (hs : ¬ Group.IsSolvable H)
    (he : excludedProper (Nat.card H)) : False := by
  rcases he with he | he
  · simp only [mem_insert, mem_singleton] at he
    rcases he with h | h | h | h | h | h | h | h | h | h
    · exact false_of_no_nonsolvable inverseFusion_zero_612.le H h hs
    · exact order756_not_simple h inferInstance
    · exact hs (order1040_isSolvable h)
    · exact no_simple_of_known_order H hs (Or.inr (Or.inr (Or.inr h)))
    · exact hs (order2080_isSolvable H h)
    · exact false_of_no_nonsolvable repeatedCycle_nonsolvable_4160 H h hs
    · exact false_of_no_nonsolvable repeatedCycle_nonsolvable_5200 H h hs
    · exact false_of_no_nonsolvable (nonsolvable_eq_zero_of_mem_transferZeroOrders (n := 5236) (by decide)).le H h hs
    · exact false_of_no_nonsolvable (nonsolvable_eq_zero_of_mem_transferZeroOrders (n := 5852) (by decide)).le H h hs
    · exact false_of_no_nonsolvable repeatedCycle_nonsolvable_6440 H h hs
  · exact impossibleProper_sound he (sylowNecessary_of_simple H hs)

private theorem zero_of_divisor_test {n : ℕ} (hn : 0 < n)
    (hc : ∀ d ∈ socleFactoredDivisors n, d ≠ n → excludedProper d)
    (hfull : ∀ H : FiniteGrp.{0}, IsSimpleGroup H → Nat.card H = n → ¬ Group.IsSolvable H → False) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hns⟩
    apply hns
    refine isSolvable_of_simple_divisor_orders (n := n) ?_ G hG
    intro H hd hi
    let : IsSimpleGroup H := hi
    by_contra hs
    by_cases h : Nat.card H = n
    · exact hfull H hi h hs
    · exact excludedProper_false H hs (hc _ (socleFactoredDivisors_eq n ▸
        Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩) h)
  simp [gWith, he]

private theorem zero_of_repeated_cycles {n p q : ℕ} (hp : p.Prime) (hn : 2 < n)
    (he : n = p * q) (hpq : ¬ p ∣ q)
    (ht : ∀ r ∈ socleFactoredDivisors q, 1 < r → r ≡ 1 [MOD p] →
      ¬ (n / r).Coprime (p - 1) → (r = p + 1 → n / r ∣ p * (p - 1)) →
      let k := (r - 1) / p
      1 < k ∧ r = k * p + 1 ∧ ¬ (n / r) * 2 ∣ p ^ k * k.factorial * (p - 1))
    (hc : ∀ d ∈ socleFactoredDivisors n, d ≠ n → excludedProper d) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  apply zero_of_divisor_test (by omega) hc
  intro H hi h hs
  let : IsSimpleGroup H := hi
  exact false_of_repeated_sylow_normalizer_test hp hn he hpq (socleFactoredDivisors_eq q ▸ ht) H h hs

private theorem repeated_zero_8320 : gWith (fun G => ¬ Group.IsSolvable G) 8320 = 0 :=
  zero_of_repeated_cycles (p := 13) (q := 640) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

private theorem repeated_zero_8624 : gWith (fun G => ¬ Group.IsSolvable G) 8624 = 0 :=
  zero_of_repeated_cycles (p := 11) (q := 784) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

private theorem repeated_zero_8840 : gWith (fun G => ¬ Group.IsSolvable G) 8840 = 0 :=
  zero_of_repeated_cycles (p := 17) (q := 520) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

private theorem repeated_zero_10400 : gWith (fun G => ¬ Group.IsSolvable G) 10400 = 0 :=
  zero_of_repeated_cycles (p := 13) (q := 800) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

private theorem repeated_zero_10472 : gWith (fun G => ¬ Group.IsSolvable G) 10472 = 0 :=
  zero_of_repeated_cycles (p := 7) (q := 1496) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

private theorem repeated_zero_11704 : gWith (fun G => ¬ Group.IsSolvable G) 11704 = 0 :=
  zero_of_repeated_cycles (p := 7) (q := 1672) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

private theorem repeated_zero_12880 : gWith (fun G => ¬ Group.IsSolvable G) 12880 = 0 :=
  zero_of_repeated_cycles (p := 23) (q := 560) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

private theorem repeated_zero_15708 : gWith (fun G => ¬ Group.IsSolvable G) 15708 = 0 :=
  zero_of_repeated_cycles (p := 11) (q := 1428) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

private theorem zero_of_excluded_divisors {n : ℕ} (hn : 0 < n)
    (h : ∀ d ∈ socleFactoredDivisors n, excludedProper d) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  apply zero_of_divisor_test hn (fun d hd _ => h d hd)
  intro H hi hc hs
  let : IsSimpleGroup H := hi
  exact excludedProper_false H hs (hc ▸ h n (socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩))

@[expose] def excludedSylowOrders : Finset ℕ :=
  knownSimpleExclusionOrders ∪ {8288, 8320, 8624, 8840, 9568, 9672, 10224, 10400, 10404, 10472, 11704, 11856, 12312, 12640, 12852, 12880, 15708}

theorem nonsolvable_zero_of_mem_excludedSylowOrders {n : ℕ} (hn : n ∈ excludedSylowOrders) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  rcases mem_union.mp hn with h | h
  · exact nonsolvable_zero_of_mem_knownSimpleExclusionOrders h
  · simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact inverseFusion_zero_8288
    · exact repeated_zero_8320
    · exact repeated_zero_8624
    · exact repeated_zero_8840
    · exact inverseFusion_zero_9568
    · exact inverseFusion_zero_9672
    · exact inverseFusion_zero_10224
    · exact repeated_zero_10400
    · exact zero_of_excluded_divisors (by decide) (by decide +kernel)
    · exact repeated_zero_10472
    · exact repeated_zero_11704
    · exact inverseFusion_zero_11856
    · exact inverseFusion_zero_12312
    · exact inverseFusion_zero_12640
    · exact zero_of_excluded_divisors (by decide) (by decide +kernel)
    · exact repeated_zero_12880
    · exact repeated_zero_15708

theorem nonsolvable_sum_sdiff_excludedSylowOrders (s : Finset ℕ) :
    (∑ n ∈ s, gWith (fun G => ¬ Group.IsSolvable G) n) =
      ∑ n ∈ s \ excludedSylowOrders, gWith (fun G => ¬ Group.IsSolvable G) n := by
  have he := sum_inter_add_sum_sdiff s excludedSylowOrders (gWith (fun G => ¬ Group.IsSolvable G))
  have hz : (∑ n ∈ s ∩ excludedSylowOrders, gWith (fun G => ¬ Group.IsSolvable G) n) = 0 :=
    sum_eq_zero fun _ hm => nonsolvable_zero_of_mem_excludedSylowOrders (mem_inter.mp hm).2
  simpa only [hz, zero_add] using he.symm

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.nonsolvable_sum_sdiff_excludedSylowOrders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.nonsolvable_sum_sdiff_excludedSylowOrders
