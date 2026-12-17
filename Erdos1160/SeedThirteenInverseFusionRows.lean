module

public import Erdos1160.ForcedInverseSylowObstruction
public import Erdos1160.SeedThirteenPrimeSocleDivisors

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def inverseFusionOrders : Finset ℕ := [4512, 4760, 5104, 5724, 7040, 7452].toFinset

private abbrev impossibleProper (m : ℕ) :=
  m.primeFactors.card ≤ 2 ∨ (∃ a ∈ cumulativeTwelveSimpleDivisorOrders, m ∣ a) ∨
    ∃ p ∈ m.primeFactors, failedSylowTest m p (m.primeFactorsList.count p)

private theorem impossibleProper_sound {m : ℕ} (hm : impossibleProper m) : ¬ sylowNecessary m := by
  intro hs
  rcases hm with h | ⟨a, ha, h⟩ | ⟨p, hp, h⟩
  · exact (not_lt_of_ge h) hs.1
  · exact hs.2.1 a ha h
  · obtain ⟨r, hr, hc⟩ := hs.2.2 p hp
    apply h r
    · simpa only [socleFactoredDivisors_eq, Nat.primeFactorsList_count_eq] using hr
    · simpa only [Nat.primeFactorsList_count_eq] using hc

private theorem zero_of_proper_and_inverse {n : ℕ} (hn : 0 < n)
    (hproper : ∀ m ∈ socleFactoredDivisors n, m ≠ n → impossibleProper m)
    (hfull : ∀ G : FiniteGrp.{0}, IsSimpleGroup G → Nat.card G = n → ¬ Group.IsSolvable G → False) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  have hsolv (G : FiniteGrp.{0}) (hG : Nat.card G = n) : Group.IsSolvable G := by
    refine isSolvable_of_simple_divisor_orders (n := n) ?_ G hG
    intro H hd hi
    let : IsSimpleGroup H := hi
    by_contra hns
    by_cases he : Nat.card H = n
    · exact hfull H hi he hns
    · exact impossibleProper_sound (hproper _ (socleFactoredDivisors_eq n ▸
        Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩) he) (sylowNecessary_of_simple H hns)
  have he : {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hns⟩
    exact hns (hsolv G hG)
  simp [gWith, he]

private def degreeStarts (n : ℕ) : Finset ℕ :=
  (socleFactoredDivisors n).filter fun a => 2 ≤ a ∧ a + 1 ∣ n

private theorem mem_degreeStarts {n a : ℕ} (hn : n ≠ 0) (ha : IsDegreeEdgeStart n a) :
    a ∈ degreeStarts n := by
  exact mem_filter.mpr ⟨socleFactoredDivisors_eq n ▸ Nat.mem_divisors.mpr ⟨ha.2.1, hn⟩, ha.1, ha.2.2⟩

private abbrev edgeTest (n p k source fiber : ℕ) :=
  (∀ a ∈ degreeStarts n, a ≠ source → (∀ b ∈ degreeStarts n, b + 1 ≠ a) ∧
    ∀ v ∈ Icc 1 k, ¬ (p : ℤ) ∣ (a : ℤ) + 2 * v) ∧
  (∀ v ∈ Icc 1 k, (p : ℤ) ∣ (source : ℤ) + 2 * v → v = fiber) ∧ ¬ fiber ∣ k

private def obstructionOfTest {n p k source fiber : ℕ} (hn : n ≠ 0)
    (ht : edgeTest n p k source fiber) : DegreeEdgeObstruction n p k where
  source := source
  fiber := fiber
  exclude a ha hne :=
    let h := ht.1 a (mem_degreeStarts hn ha) hne
    ⟨fun _ hb => h.1 _ (mem_degreeStarts hn hb), fun _ hv hle => h.2 _ (mem_Icc.mpr ⟨hv, hle⟩)⟩
  force v hv hle := ht.2.1 v (mem_Icc.mpr ⟨hv, hle⟩)
  not_dvd := ht.2.2

private theorem inverseFusion_test {n p k q source fiber : ℕ} (hn : 0 < n)
    (hp : p.Prime) (hp2 : 2 < p) (hpk : p = 2 * k + 1)
    (hm : n = p * q) (hpq : ¬ p ∣ q)
    (hs : ∀ r ∈ socleFactoredDivisors q, 1 < r → r ≡ 1 [MOD p] →
      ¬ (n / r).Coprime (p - 1) → n / r = 2 * p)
    (ht : edgeTest n p k source fiber)
    (hproper : ∀ m ∈ socleFactoredDivisors n, m ≠ n → impossibleProper m) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  apply zero_of_proper_and_inverse hn hproper
  intro G hi hG hns
  let : IsSimpleGroup G := hi
  exact false_of_forced_inverse_sylow hp hp2 hpk hm hpq (socleFactoredDivisors_eq q ▸ hs)
    (obstructionOfTest hn.ne' ht) G hG hns

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem inverseFusion_zero_4512 : gWith (fun G => ¬ Group.IsSolvable G) 4512 = 0 :=
  inverseFusion_test (p := 47) (k := 23) (q := 96) (source := 3) (fiber := 22)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem inverseFusion_zero_4760 : gWith (fun G => ¬ Group.IsSolvable G) 4760 = 0 :=
  inverseFusion_test (p := 5) (k := 2) (q := 952) (source := 4) (fiber := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem inverseFusion_zero_5104 : gWith (fun G => ¬ Group.IsSolvable G) 5104 = 0 :=
  inverseFusion_test (p := 11) (k := 5) (q := 464) (source := 0) (fiber := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem inverseFusion_zero_5724 : gWith (fun G => ¬ Group.IsSolvable G) 5724 = 0 :=
  inverseFusion_test (p := 53) (k := 26) (q := 108) (source := 3) (fiber := 25)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem inverseFusion_zero_7040 : gWith (fun G => ¬ Group.IsSolvable G) 7040 = 0 :=
  inverseFusion_test (p := 11) (k := 5) (q := 640) (source := 4) (fiber := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem inverseFusion_zero_7452 : gWith (fun G => ¬ Group.IsSolvable G) 7452 = 0 :=
  inverseFusion_test (p := 23) (k := 11) (q := 324) (source := 3) (fiber := 10)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem nonsolvable_eq_zero_of_mem_inverseFusionOrders {n : ℕ} (hn : n ∈ inverseFusionOrders) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  simp only [inverseFusionOrders, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl
  · exact inverseFusion_zero_4512
  · exact inverseFusion_zero_4760
  · exact inverseFusion_zero_5104
  · exact inverseFusion_zero_5724
  · exact inverseFusion_zero_7040
  · exact inverseFusion_zero_7452

end Erdos1160.SeedThirteen
