module

public import Erdos1160.PairedPrimeTraceRestriction
public import Erdos1160.Order3744Fourier

@[expose] public section

open Finset

namespace Erdos1160.Order3744

theorem stdAddChar_nat (n : ℕ) :
    ZMod.stdAddChar (n : R) = ZMod.stdAddChar (1 : R) ^ n := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact PairedPrime.stdAddChar_nat (p := 13) n

theorem primitive_thirteenth_root : IsPrimitiveRoot (ZMod.stdAddChar (1 : R)) 13 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact PairedPrime.primitive_root (p := 13)

theorem phase_eq_pow (j a : R) :
    phase j a = (ZMod.stdAddChar (1 : R) ^ j.val) ^ a.val := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact PairedPrime.phase_eq_pow j a

theorem star_phase (j a : R) : starRingEnd ℂ (phase j a) = phase j (-a) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact PairedPrime.star_phase j a

/-- The single eigenspace decomposition for a representation computes its trace at every power. -/
theorem exists_trace_restriction {G : Type*} [Group G] [Fintype G] (χ : Irr G)
    (x : G) (hx : x ^ 13 = 1) :
    ∃ m : R → ℕ, ∀ a : R, χ (x ^ a.val) = ∑ j, (m j : ℂ) * phase j a := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact PairedPrime.exists_trace_restriction χ x hx

theorem representation_columns {G : Type*} [Group G] [Fintype G]
    (x : G) (horder : orderOf x = 13)
    (hcent : ∀ a : R, a ≠ 0 →
      Nat.card (Subgroup.centralizer ({x ^ a.val} : Set G)) = 13)
    (hfusion : ∀ a b : R, a ≠ 0 → b ≠ 0 →
      (IsConj (x ^ a.val) (x ^ b.val) ↔ b = a ∨ b = -a)) :
    ∃ m : Irr G → R → ℕ,
      (∀ χ a, χ (x ^ a.val) = ∑ j, (m χ j : ℂ) * phase j a) ∧
      (∀ χ t, m χ (-t) = m χ t) ∧
      ∀ t : R, t ≠ 0 →
        (∑ χ, ((m χ 0 : ℤ) - m χ t) ^ 2 = 3) ∧
        (∑ χ, (χ.degreeNat : ℤ) * ((m χ 0 : ℤ) - m χ t) = 0) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact PairedPrime.representation_columns (by decide : 2 < 13) x horder hcent hfusion

end Erdos1160.Order3744
