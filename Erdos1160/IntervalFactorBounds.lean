module

public import Erdos1160.FifteenExtendedFactorBounds
public import Erdos1160.IntervalSylowMark

import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.FifteenOrder32736Simple
import Erdos1160.FifteenPrimeSuccessorSimpleCounts
import Erdos1160.FifteenSylowDegreeCounts
import Erdos1160.Order20160Conclusion
import Erdos1160.Order25920SimpleCount
import Erdos1160.Order29120SimpleCount
import Erdos1160.Order32256SimpleCount
import Erdos1160.PrimeOrderGeneratorCensus

/-!
# Class and automorphism bounds for the interval comparisons

Use the simple class counts at the orders themselves. To bound automorphisms,
choose generators of prime order. A proper subgroup generated before the last
step has index large enough for the action on its cosets to be faithful.
The table of marked Sylow subgroups supplies both bounds at larger orders.
-/

@[expose] public section

open Finset

namespace Erdos1160

open SeedThirteen SeedFifteen

def intervalFactorOrders : Finset ℕ :=
  extendedFactorOrders ∪ {18816, 20160, 24000, 25308, 25920, 27000, 29120, 32256, 32736} ∪
    (SylowMark.rows.map SylowMark.order).toFinset

def intervalFactorCap (s : ℕ) : ℕ :=
  match SylowMark.atOrder s with
  | some x => x.cap
  | none =>
      if s ∈ extendedFactorOrders then extendedFactorCap s else
      if s = 20160 then 2 ^ 150 + 2 ^ 136 else
      if s = 24000 then 2 ^ 90 else
      if s = 25308 then 1589659519990672490875903 else
      if s = 25920 then 3494787186447818324615765404432162552466595 else
      if s = 27000 then 2 ^ 108 else
      if s = 29120 then 2 ^ 89 else
      if s = 32256 then 64463582850738093466509490725165465600000000 else
      if s = 32736 then 9762563248006594509753632 else
      2 ^ 144

def intervalAutCap (s : ℕ) : ℕ :=
  match SylowMark.atOrder s with
  | some x => s ^ x.rank
  | none =>
      if s ∈ extendedFactorOrders then extendedAutCap s else
      s ^ (if s = 25308 then 2 else if s = 29120 ∨ s = 32736 then 3 else if s = 18816 then 4 else 5)

private theorem aut_le_of_generators {s p r : ℕ} (hp : p.Prime) (hd : p ∣ s) (hr : 0 < r)
    (ht : ∀ d ∈ socleFactoredDivisors s, p ∣ d → d < s →
      (s / d ≤ 32 → s ∣ (s / d).factorial) → d < p ^ r)
    (G : FiniteGrp.{0}) (hi : IsSimpleGroup G) (_ : ¬ IsMulCommutative G) (hg : Nat.card G = s) :
    Nat.card (MulAut G) ≤ s ^ r := by
  let : IsSimpleGroup G := hi
  rw [socleFactoredDivisors_eq] at ht
  obtain ⟨T, hT, _, hgen⟩ := exists_generators_of_prime_order_test hp (hg.symm ▸ hd) hg hr ht
  have h := card_mulAut_le_card_pow_rank G
  rw [hg] at h
  exact h.trans (Nat.pow_le_pow_right (hg ▸ Nat.card_pos) ((Group.rank_le hgen).trans hT))

private theorem class_le_of_simple {s b : ℕ} (h : gWith (fun G => IsSimpleGroup G) s ≤ b) :
    gWith (fun G => IsSimpleGroup G ∧ ¬ IsMulCommutative G) s ≤ b :=
  (Higman.gWith_le_of_order_cover (fun _ _ hh => hh.1)).trans h

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem interval_factor_bounds {s : ℕ} (hs : s ∈ intervalFactorOrders) :
    (∀ H : FiniteGrp.{0}, IsSimpleGroup H → ¬ IsMulCommutative H → Nat.card H = s →
      Nat.card (MulAut H) ≤ intervalAutCap s) ∧
    gWith (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s ≤ intervalFactorCap s := by
  cases hx : SylowMark.atOrder s with
  | some x =>
    simp only [intervalAutCap, intervalFactorCap, hx]
    obtain ⟨ha, hc⟩ := SylowMark.bounds hx
    exact ⟨fun G hi _ hg => ha G hi hg, class_le_of_simple hc⟩
  | none =>
    have hn : s ∉ (SylowMark.rows.map SylowMark.order).toFinset := by
      intro hs'
      obtain ⟨x, hm, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hs')
      exact (List.find?_eq_none.mp hx x hm) (by simp)
    simp only [intervalAutCap, intervalFactorCap, hx]
    by_cases he : s ∈ extendedFactorOrders
    · simpa only [ite_eq_left he] using extended_factor_bounds he
    simp only [ite_eq_right he]
    simp only [intervalFactorOrders, mem_union, he, hn, or_false, false_or,
      mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨aut_le_of_generators (p := 7) (r := 4) (by decide) (by decide) (by decide)
        (by decide +kernel), class_le_of_simple simple_18816_le⟩
    · exact ⟨aut_le_of_generators (p := 7) (r := 5) (by decide) (by decide) (by decide)
        (by decide +kernel), class_le_of_simple Order20160.simple_count⟩
    · exact ⟨aut_le_of_generators (p := 5) (r := 5) (by decide) (by decide) (by decide)
        (by decide +kernel), class_le_of_simple (simple_le_of_sylow_mark
          (p := 5) (a := 3) (d := 16) (k := 0) (by decide +kernel))⟩
    · exact ⟨aut_le_of_generators (p := 37) (r := 2) (by decide) (by decide) (by decide)
        (by decide +kernel), class_le_of_simple gWith_order25308_simple_le⟩
    · exact ⟨aut_le_of_generators (p := 5) (r := 5) (by decide) (by decide) (by decide)
        (by decide +kernel), class_le_of_simple Order25920.gWith_order25920_simple_le⟩
    · exact ⟨aut_le_of_generators (p := 5) (r := 5) (by decide) (by decide) (by decide)
        (by decide +kernel), class_le_of_simple (simple_le_of_sylow_mark
          (p := 5) (a := 3) (d := 18) (k := 0) (by decide +kernel))⟩
    · exact ⟨aut_le_of_generators (p := 13) (r := 3) (by decide) (by decide) (by decide)
        (by decide +kernel), class_le_of_simple Order29120.gWith_order29120_simple_le⟩
    · exact ⟨aut_le_of_generators (p := 7) (r := 5) (by decide) (by decide) (by decide)
        (by decide +kernel), class_le_of_simple gWith_order32256_simple_le⟩
    · exact ⟨aut_le_of_generators (p := 31) (r := 3) (by decide) (by decide) (by decide)
        (by decide +kernel), class_le_of_simple gWith_order32736_simple_le⟩

end Erdos1160

/-- info: 'Erdos1160.interval_factor_bounds' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.interval_factor_bounds
