module

public import Erdos1160.IntervalMixedBound
public import Erdos1160.IntervalSylowProfile
public import Erdos1160.SevenLineBounds

/-!
# Simple group counts by descending permutation degree

After a failed generation step the new coset action may be much smaller.
Change the order of the last generator at each step. At order 97,020 the
normalizer counts first exclude 99 Sylow seven-subgroups, leaving a
faithful action on at most 44 points.
-/

@[expose] public section

namespace Erdos1160.SylowPartners

open SeedThirteen

set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

theorem degree97020 (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 97020) :
    ∃ f : G →* Equiv.Perm (Fin 44), Function.Injective f := by
  have hns : ¬ Group.IsSolvable G := by
    intro hv
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr hv)
    have hp := IsSimpleGroup.prime_card (α := G)
    rw [hG] at hp
    exact (hp.eq_one_or_self_of_dvd 2 (by decide)).elim (by decide) (by decide)
  have h := ForcedNormalizer.profile (by decide) (by decide) hG hns
  have ht := h.link 5 1 7 2 (by decide) (by decide) (by decide +kernel)
  have hr := h.count 5 1 (by decide)
  have he : ∀ r ∈ socleFactoredDivisors (97020 / 5 ^ 1),
      ForcedNormalizer.Count 97020 5 1 r →
      ¬ ForcedNormalizer.Link 97020 5 1 r 7 2 99 := by decide +kernel
  have hx : Nat.card (Sylow 7 G) ≠ 99 := fun hx => he _ hr.1 hr (hx ▸ ht)
  have hall : ∀ r ∈ socleFactoredDivisors 1980, r ≠ 99 →
      SquareDegreeAt 97020 7 1980 44 r := by decide +kernel
  exact exists_embedding_of_prime_square_count (p := 7) (m := 1980) (by decide) hG
    (by decide) (by decide) (by decide) (hall _ (h.count 7 2 (by decide)).1 hx)

theorem staged54000 : gWith (fun G => IsSimpleGroup G) 54000 ≤ 2 ^ 187 := by
  refine simple_le_of_stages (s := 5) (d := 36) (by decide +kernel) ?_
  refine stage_le (p := 5) (a := 3) (q := 2) (r := 2) (e := 36) (f := 18)
    (c := 2 ^ 68) (by decide +kernel) ?_
  refine stage_le (p := 5) (a := 3) (q := 2) (r := 3) (e := 18) (f := 0)
    (c := 0) (by decide +kernel) ?_
  exact degree_zero (by decide)

theorem staged132300 : gWith (fun G => IsSimpleGroup G) 132300 ≤ 2 ^ 265 := by
  refine simple_le_of_stages (s := 7) (d := 50) (by decide +kernel) ?_
  refine stage_le (p := 7) (a := 2) (q := 2) (r := 2) (e := 50) (f := 45)
    (c := 2 ^ 251) (by decide +kernel) ?_
  refine stage_le (p := 7) (a := 2) (q := 2) (r := 3) (e := 45) (f := 30)
    (c := 2 ^ 157) (by decide +kernel) ?_
  refine stage_le (p := 7) (a := 2) (q := 2) (r := 5) (e := 30) (f := 18)
    (c := 2 ^ 74) (by decide +kernel) ?_
  refine stage_le (p := 7) (a := 2) (q := 2) (r := 7) (e := 18) (f := 0)
    (c := 0) (by decide +kernel) ?_
  exact degree_zero (by decide)

theorem staged255528 : gWith (fun G => IsSimpleGroup G) 255528 ≤ 2 ^ 270 := by
  refine simple_le_of_stages (s := 13) (d := 54) (by decide +kernel) ?_
  refine stage_le (p := 13) (a := 2) (q := 2) (r := 2) (e := 54) (f := 27)
    (c := 2 ^ 117) (by decide +kernel) ?_
  refine stage_le (p := 13) (a := 2) (q := 2) (r := 3) (e := 27) (f := 0)
    (c := 0) (by decide +kernel) ?_
  exact degree_zero (by decide)

theorem staged97020 : gWith (fun G => IsSimpleGroup G) 97020 ≤ 2 ^ 219 := by
  have h : gWith (Admits 44) 97020 ≤ 2 ^ 219 := by
    refine stage_le (p := 7) (a := 2) (q := 2) (r := 2) (e := 44) (f := 33)
      (c := 2 ^ 164) (by decide +kernel) ?_
    refine stage_le (p := 7) (a := 2) (q := 2) (r := 3) (e := 33) (f := 22)
      (c := 2 ^ 102) (by decide +kernel) ?_
    refine stage_le (p := 7) (a := 2) (q := 2) (r := 5) (e := 22) (f := 0)
      (c := 0) (by decide +kernel) ?_
    exact degree_zero (by decide)
  refine (Higman.gWith_le_of_order_cover ?_).trans h
  intro G hG hi
  let : IsSimpleGroup G := hi
  exact ⟨hi, degree97020 G hG⟩

def stagedBounds : List (ℕ × ℕ) :=
  [(35280, 2 ^ 58), (42336, 2 ^ 187), (54000, 2 ^ 187), (70560, 2 ^ 120),
    (97020, 2 ^ 219), (132300, 2 ^ 265), (255528, 2 ^ 270)]

set_option exponentiation.threshold 320 in
theorem staged_le {n b : ℕ} (h : (n, b) ∈ stagedBounds) :
    gWith (fun G => IsSimpleGroup G) n ≤ b := by
  simp only [stagedBounds, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact staged35280
  · exact staged42336
  · exact staged54000
  · exact staged70560
  · exact staged97020
  · exact staged132300
  · exact staged255528

end Erdos1160.SylowPartners

/-- info: 'Erdos1160.SylowPartners.staged_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SylowPartners.staged_le
