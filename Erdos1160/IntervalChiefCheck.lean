module

public import Erdos1160.IntervalCentralDivisibility
public import Erdos1160.IntervalChief
public import Erdos1160.IntervalKleinOrders
public import Erdos1160.IntervalOddCentralizers
public import Erdos1160.IntervalSylowConflicts
public import Erdos1160.Order124992Involutions
public import Erdos1160.SharedEleven

/-!
# Checking a chief factor comparison

Each order gives a table of upper bounds over its divisors. The input
lists only possible simple socles. Character equations eliminate some
orders shared by several tables. At the full order we can either exclude
a simple group or use the count from a marked Sylow subgroup.
-/

@[expose] public section

open Finset

namespace Erdos1160.ChiefFactors

open SeedThirteen SeedFifteen

def characterPairs : List (ℕ × ℕ) := [
  (1920, 3), (4800, 3), (12000, 3), (17820, 11), (19320, 23), (19440, 5),
  (20400, 17), (21120, 11), (22176, 11),
  (22200, 37), (23408, 19), (23800, 17), (25760, 23), (26208, 13), (27360, 19),
  (28980, 23), (31248, 31), (32340, 11), (35112, 19), (36720, 17), (38304, 19),
  (38640, 23), (38880, 5), (40800, 17), (40824, 7), (41400, 23), (44400, 37),
  (47880, 19), (48000, 3), (48960, 17), (49500, 11), (50616, 19), (50820, 7),
  (51300, 19), (52200, 29), (52668, 19), (55200, 23), (55800, 31), (57960, 23), (58240, 13),
  (60900, 29), (61152, 13), (61200, 17), (62496, 31), (63840, 19), (65472, 31), (66600, 37),
  (70224, 19), (75900, 11), (77280, 23), (81600, 17), (82800, 23), (91080, 23),
  (91728, 13), (95760, 19), (104400, 29), (111600, 31), (115920, 23), (116640, 5),
  (122400, 17), (124200, 23), (127920, 41), (133200, 37), (136620, 23), (165600, 23),
  (182160, 23), (183456, 13), (183600, 17), (191520, 19), (191880, 41), (192000, 3),
  (208800, 29), (210672, 19), (223200, 31), (227700, 23), (231840, 23), (244800, 17),
  (248400, 23), (249984, 31), (255840, 41)]

def noCharacter (s p : ℕ) : Prop :=
  s ≠ 60 ∧ p.Prime ∧ p ∣ s ∧ ¬ p ∣ s / p ∧
    ∀ r ∈ socleFactoredDivisors (s / p), primeSylowIncidenceConditions 10 s p r →
      ¬ characterAtCount s p r

instance (s p : ℕ) : Decidable (noCharacter s p) := by
  unfold noCharacter
  infer_instance

theorem character_test {s p : ℕ} (h : SocleOrder s) (htest : noCharacter s p) : False := by
  obtain ⟨hne, hp, hd, ha, ht⟩ := htest
  obtain ⟨f, hf⟩ := (h.sylow.resolve_left hne).counts
  obtain ⟨hr, hi, hc, _⟩ := hf p ⟨hp, hd, ha⟩
  rw [socleFactoredDivisors_eq] at ht
  exact ht _ hr hi hc

private theorem test_cons {a p : ℕ} {xs : List (ℕ × ℕ)}
    (h : noCharacter a p) (hs : ∀ x ∈ xs, noCharacter x.1 x.2) :
    ∀ x ∈ (a, p) :: xs, noCharacter x.1 x.2 := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | ht
  · exact h
  · exact hs x ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
theorem not_mem_characterPairs {s : ℕ} (h : SocleOrder s) :
    s ∉ characterPairs.map Prod.fst := by
  have test : ∀ x ∈ characterPairs, noCharacter x.1 x.2 := by
    unfold characterPairs
    repeat' apply test_cons
    all_goals decide +kernel
  intro hs
  obtain ⟨⟨n, p⟩, hm, rfl⟩ := List.mem_map.mp hs
  exact character_test h (test (n, p) hm)

/- The involution equations rule out the remaining Sylow counts. -/
private theorem not_of_moments {n p : ℕ} (hne : n ≠ 60) (hp : PrimeDividesOnce n p)
    (h : ∀ r ∈ socleFactoredDivisors (n / p), primeSylowIncidenceConditions 10 n p r →
      characterAtCount n p r → ¬ momentAtCount n p r) : ¬ SocleOrder n := by
  intro hs
  obtain ⟨f, hf⟩ := (hs.sylow.resolve_left hne).counts
  obtain ⟨hr, hi, hc, hm, _⟩ := hf p hp
  rw [socleFactoredDivisors_eq] at h
  exact h _ hr hi hc hm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 18000000 in
private theorem not_mem_moments {s : ℕ} (h : SocleOrder s) :
    s ∉ ({34560, 38400, 42840, 51120, 63960, 76800, 96000, 124992} : Finset ℕ) := by
  simp only [mem_insert, mem_singleton]
  rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · exact h.positive.ne' CharacterRows.simple_34560_eq_zero
  · exact not_of_moments (p := 3) (by decide) (by unfold PrimeDividesOnce; decide)
      (by decide +kernel) h
  · exact h.positive.ne' CharacterRows.simple_42840_eq_zero
  · exact not_of_moments (p := 71) (by decide) (by unfold PrimeDividesOnce; decide)
      (by decide +kernel) h
  · exact h.positive.ne' CharacterRows.simple_63960_eq_zero
  · exact not_of_moments (p := 3) (by decide) (by unfold PrimeDividesOnce; decide)
      (by decide +kernel) h
  · exact h.positive.ne' CharacterRows.simple_96000_eq_zero
  · exact h.positive.ne' CharacterRows.simple_124992_eq_zero

def Excluded (s : ℕ) : Prop :=
  (s ≠ 60 ∧ (s.primeFactorsList.length < 5 ∨ (¬ 8 ∣ s ∧ ¬ 12 ∣ s))) ∨
  (s.primeFactorsList.length = 6 ∧ 16 ∣ s) ∨
  s ∈ zeroFactorInventory ∨ s ∈ characterExclusions ∨ s ∈ characterPairs.map Prod.fst ∨
  s ∈ ({34560, 38400, 42840, 51120, 63960, 76800, 96000, 124992} : Finset ℕ) ∨
  s ∈ KleinCounts.excludedOrders ∨ s ∈ SharedLine.exclusions ∨
  s ∈ ForcedNormalizer.excludedOrders ∨
  ExcludedByDivisorTest s ∨ ExcludedBySimpleAction s

noncomputable instance (s : ℕ) : Decidable (Excluded s) := by
  unfold Excluded
  infer_instance

theorem not_excluded {s : ℕ} (h : SocleOrder s) : ¬ Excluded s := by
  rintro (⟨hne, ha⟩ | ⟨h6, h16⟩ | he | he | he | he | he | he | he | he | he)
  · have hp := h.sylow.resolve_left hne
    exact ha.elim (fun h => hp.factors.not_gt h)
      (fun h => h.2 (hp.binary.resolve_left h.1))
  · exact h.six h6 h16
  · exact h.inventory he
  · exact h.character he
  · exact not_mem_characterPairs h he
  · exact not_mem_moments h he
  · exact h.positive.ne' (KleinCounts.simple_zero he)
  · exact h.positive.ne' (SharedLine.eleven_zero he)
  · exact h.positive.ne' (ForcedNormalizer.simple_zero he)
  · exact h.divisor he
  · exact h.action he

def simpleCap (n : ℕ) : ℕ :=
  match SylowMark.atOrder n with
  | some x => x.cap
  | none => 0

/-- A sufficient arithmetic test with possible proper simple factors `S`. -/
def Check (m n : ℕ) (S : Finset ℕ) : Prop :=
  0 < n ∧ (∀ s ∈ socleFactoredDivisors n, s = n ∨ s ∈ S ∨ Excluded s) ∧
  (∀ a ∈ insert n S, ∀ b ∈ insert n S, ∀ c ∈ insert n S, ¬ a * b * c ∣ n) ∧
  (∀ s ∈ S, s ∈ intervalFactorOrders) ∧
  ((SylowMark.atOrder n).isSome ∨ Excluded n) ∧ Fits m n S (simpleCap n)

noncomputable instance (m n : ℕ) (S : Finset ℕ) : Decidable (Check m n S) := by
  unfold Check
  infer_instance

theorem comparison_of_check {m n : ℕ} {S : Finset ℕ} (h : Check m n S) :
    ChiefComparison m n := by
  obtain ⟨hn, hc, htriple, hknown, hs, hf⟩ := h
  refine ⟨S, simpleCap n, ⟨?_, htriple, fun a ha => hknown a ha⟩, hf, ?_⟩
  · intro s hd hne h
    rw [socleFactoredDivisors_eq] at hc
    exact ((hc s (Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩)).resolve_left hne).resolve_right
      (not_excluded h)
  · intro h
    have ht := hs.resolve_right (not_excluded h)
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ht
    simpa only [simpleCap, hx] using (SylowMark.bounds hx).2

theorem pointwise_of_check {m n : ℕ} {S : Finset ℕ} (h : Check m n S) :
    g n < g (2 ^ m) :=
  pointwise_of_chief_comparison h.1 (comparison_of_check h)

end Erdos1160.ChiefFactors

/-- info: 'Erdos1160.ChiefFactors.pointwise_of_check' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.ChiefFactors.pointwise_of_check
