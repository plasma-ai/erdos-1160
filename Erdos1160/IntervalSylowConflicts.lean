module

public import Erdos1160.IntervalSylowProfile

/-!
# Excluding orders by simultaneous Sylow counts

The prime dividing the order once acts on a Sylow subgroup for the
other prime. The fixed subgroup test forces centralization. Compare
the counts in the two normalizers before testing characters.
-/

@[expose] public section

namespace Erdos1160.ForcedNormalizer

open SeedThirteen SeedFifteen

def Conflict (n p q a : ℕ) : Prop :=
  2 < n ∧ 2 ∣ n ∧ PrimeDividesOnce n p ∧ Full n q a ∧ 1 < n / q ^ a ∧
    (∀ t ∈ (q ^ a).divisors, q ^ a ≡ t [MOD p] → t = q ^ a) ∧
    ∀ s ∈ socleFactoredDivisors (n / q ^ a), Count n q a s →
      (a = 2 ∧ SquareDegreeAt n q (n / q ^ a) 1 s) ∨
      ∀ r ∈ socleFactoredDivisors (n / p ^ 1), primeSylowIncidenceConditions 10 n p r →
        Link n p 1 r q a s → ¬ characterAtCount n p r

instance (n p q a : ℕ) : Decidable (Conflict n p q a) := by
  unfold Conflict PrimeDividesOnce
  infer_instance

theorem zero_of_conflict {n p q a : ℕ} (h : Conflict n p q a) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  obtain ⟨hgt, h₂, hp, hq, hm, ht, hx⟩ := h
  apply zero_of_profile hgt h₂
  intro f hf
  have hp' : Full n p 1 := by
    simpa only [Full, PrimeDividesOnce, pow_one, Nat.zero_lt_one, true_and] using hp
  have hs := hf.count q a hq
  rcases hx _ hs.1 hs with ⟨rfl, he⟩ | he
  · exact hf.square q hq hm he
  obtain ⟨hi, hc, _⟩ := hf.once p hp
  exact he _ (hf.count p 1 hp').1 hi (hf.link p 1 q a hp' hq ht) hc

set_option maxRecDepth 8192
set_option maxHeartbeats 24000000

theorem zero45540 : gWith (fun G => IsSimpleGroup G) 45540 = 0 := by
  apply zero_of_profile (by decide) (by decide)
  intro f h
  have h₃ := h.count 3 2 (by decide)
  have h₅ := h.count 5 1 (by decide)
  have h₁₁ := h.count 11 1 (by decide)
  have h₂₃ := h.count 23 1 (by decide)
  obtain ⟨hi, hc, _⟩ := h.once 5 (by unfold PrimeDividesOnce; decide)
  have ha : ∀ r ∈ socleFactoredDivisors (45540 / 5 ^ 1),
      primeSylowIncidenceConditions 10 45540 5 r → characterAtCount 45540 5 r →
      ∀ s ∈ socleFactoredDivisors (45540 / 23 ^ 1),
        Count 45540 23 1 s → Link 45540 23 1 s 5 1 r → r = 506 := by decide +kernel
  have hr := ha _ h₅.1 hi hc _ h₂₃.1 h₂₃
    (h.link 23 1 5 1 (by decide) (by decide) (by decide +kernel))
  have hb : ∀ s ∈ socleFactoredDivisors (45540 / 3 ^ 2),
      Count 45540 3 2 s → Link 45540 3 2 s 5 1 506 → s = 46 := by decide +kernel
  have hs := hb _ h₃.1 h₃
    (hr ▸ h.link 3 2 5 1 (by decide) (by decide) (by decide +kernel))
  have hd : ∀ t ∈ socleFactoredDivisors (45540 / 11 ^ 1),
      Count 45540 11 1 t → ¬ Link 45540 11 1 t 3 2 46 := by decide +kernel
  exact hd _ h₁₁.1 h₁₁ (hs ▸ h.link 11 1 3 2 (by decide) (by decide) (by decide +kernel))

def excludedOrders : Finset ℕ := {45540, 125440, 191100, 219520, 250880}

theorem simple_zero {n : ℕ} (h : n ∈ excludedOrders) :
    gWith (fun G => IsSimpleGroup G) n = 0 := by
  simp only [excludedOrders, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact zero45540
  · exact zero_of_conflict (p := 5) (q := 7) (a := 2) (by decide +kernel)
  · exact zero_of_conflict (p := 13) (q := 7) (a := 2) (by decide +kernel)
  · exact zero_of_conflict (p := 5) (q := 7) (a := 3) (by decide +kernel)
  · exact zero_of_conflict (p := 5) (q := 7) (a := 2) (by decide +kernel)

end Erdos1160.ForcedNormalizer

/-- info: 'Erdos1160.ForcedNormalizer.simple_zero' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.ForcedNormalizer.simple_zero
