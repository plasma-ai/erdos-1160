module

public import Erdos1160.KleinPossible
public import Erdos1160.SeedThirteenPrimeSocleDivisors

/-!
# Testing the involution section equations

The first two signed degrees determine the third. Distinct degrees
fix all three traces. Otherwise two traces determine the last one.
-/

@[expose] public section

open Finset Erdos1160.SeedThirteen

namespace Erdos1160.Klein

def degrees (m : ℕ) : Finset ℤ :=
  ((socleFactoredDivisors m).filter fun d => 3 ≤ d ∧ d ^ 2 ≤ 4 * m).biUnion
    fun d => {(d : ℤ), -(d : ℤ)}

def GoodTrace (m k : ℕ) (r w : ℤ) : Prop :=
  -((r.natAbs : ℕ) : ℤ) < w ∧ w < r.natAbs ∧ 4 ∣ r - w ∧
    (r.natAbs : ℤ) ∣ (↑(m / k) : ℤ) * w ∧ w ^ 2 ≤ 4 * (k : ℤ)

instance (m k : ℕ) (r w : ℤ) : Decidable (GoodTrace m k r w) := by
  unfold GoodTrace
  infer_instance

def traces (m k : ℕ) (r : ℤ) : Finset ℤ :=
  (Icc (-(r.natAbs : ℤ)) (r.natAbs : ℤ)).filter (GoodTrace m k r)

def productTest (m k : ℕ) (a b c x y z : ℤ) : Bool :=
  decide (∃ h ∈ socleFactoredDivisors k,
    (a.natAbs = 3 ∨ b.natAbs = 3 ∨ c.natAbs = 3 → h = k) ∧
      (4 : ℤ) * m + weight m a x + weight m b y + weight m c z = 32 * k * (h : ℤ) ^ 2)

def traceTest (m k : ℕ) (a b c : ℤ) : Bool :=
  if a ≠ b ∧ a ≠ c ∧ b ≠ c then
    decide (GoodTrace m k a 1 ∧ GoodTrace m k b 1 ∧ GoodTrace m k c 1 ∧
      productTest m k a b c 1 1 1 = true)
  else
    decide (∃ x ∈ traces m k a, ∃ y ∈ traces m k b,
      GoodTrace m k c (3 - x - y) ∧ productTest m k a b c x y (3 - x - y) = true)

def sectionTest (m : ℕ) (keep : ℕ → ℕ → Bool) : Bool :=
  decide (∃ a ∈ degrees m, ∃ b ∈ degrees m,
    -1 - a - b ∈ degrees m ∧ ∃ k ∈ socleFactoredDivisors m,
      keep k a.natAbs = true ∧ keep k b.natAbs = true ∧ keep k (-1 - a - b).natAbs = true ∧
      traceTest m k a b (-1 - a - b) = true)

variable {m k : ℕ} {r w : ℤ}

theorem Entry.degree (e : Entry m k r w) (hm : m ≠ 0) : r ∈ degrees m := by
  rw [degrees, socleFactoredDivisors_eq]
  refine mem_biUnion.mpr ⟨r.natAbs, mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨e.2.2.1, hm⟩, e.1, e.2.1⟩, ?_⟩
  rw [mem_insert, mem_singleton]
  omega

theorem Entry.trace (e : Entry m k r w) : w ∈ traces m k r :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨e.2.2.2.1.le, e.2.2.2.2.1.le⟩, e.2.2.2⟩

theorem Possible.test {keep : ℕ → ℕ → Bool} (p : Possible keep m) : sectionTest m keep = true := by
  obtain ⟨k, hk, h, hh, a, b, c, x, y, z, ha, hb, hc, h₁, h₂, h₃, hd, hs, hu, ht, he⟩ := p
  have hm := (Nat.mem_divisors.mp hk).2
  have hp : productTest m k a b c x y z = true := by
    rw [productTest, decide_eq_true_eq, socleFactoredDivisors_eq]
    exact ⟨h, hh, ht, he⟩
  rw [sectionTest, decide_eq_true_eq, socleFactoredDivisors_eq]
  refine ⟨a, ha.degree hm, b, hb.degree hm, ?_⟩
  rw [show -1 - a - b = c by omega]
  refine ⟨hc.degree hm, k, hk, h₁, h₂, h₃, ?_⟩
  rw [traceTest]
  split
  · next hne =>
    obtain ⟨rfl, rfl, rfl⟩ := hu hne.1 hne.2.1 hne.2.2
    rw [decide_eq_true_eq]
    exact ⟨ha.2.2.2, hb.2.2.2, hc.2.2.2, hp⟩
  · rw [decide_eq_true_eq]
    refine ⟨x, ha.trace, y, hb.trace, ?_⟩
    rw [show 3 - x - y = z by omega]
    exact ⟨hc.2.2.2, hp⟩

end Erdos1160.Klein
