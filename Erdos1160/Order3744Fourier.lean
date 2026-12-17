module

public import Erdos1160.PairedPrimeFourier

@[expose] public section

open Finset

namespace Erdos1160.Order3744

abbrev R := ZMod 13

noncomputable def phase (t a : R) : ℂ := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact PairedPrime.phase t a

noncomputable def difference (t a : R) : ℂ := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact PairedPrime.difference t a

@[simp] theorem phase_zero_left (a : R) : phase 0 a = 1 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact PairedPrime.phase_zero_left a

@[simp] theorem phase_zero_right (t : R) : phase t 0 = 1 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact PairedPrime.phase_zero_right t

@[simp] theorem difference_zero (t : R) : difference t 0 = 0 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact PairedPrime.difference_zero t

theorem phase_mul (s t a : R) : phase s a * phase t a = phase (s + t) a := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact PairedPrime.phase_mul s t a

theorem phase_neg_right (t a : R) : phase t (-a) = phase (-t) a := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact PairedPrime.phase_neg_right t a

theorem sum_phase (t : R) : ∑ a, phase t a = if t = 0 then 13 else 0 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact PairedPrime.sum_phase t

theorem paired_root_orthogonality {t : R} (ht : t ≠ 0) :
    ∑ a, difference t a * (difference t a + difference t (-a)) = 39 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  convert PairedPrime.paired_root_orthogonality (by decide : 2 < 13) ht using 1 <;> norm_num [difference]

theorem invert_expansion (T : R → ℂ) (m : R → ℕ)
    (hexp : ∀ a, T a = ∑ j, (m j : ℂ) * phase j a) (t : R) :
    ∑ a, phase (-t) a * T a = 13 * (m t : ℂ) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact PairedPrime.invert_expansion T m hexp t

theorem difference_coefficient (T : R → ℂ) (m : R → ℕ)
    (hexp : ∀ a, T a = ∑ j, (m j : ℂ) * phase j a) (t : R) :
    ∑ a, difference (-t) a * T a = 13 * ((m 0 : ℂ) - m t) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact PairedPrime.difference_coefficient T m hexp t

theorem multiplicity_neg (T : R → ℂ) (m : R → ℕ)
    (hexp : ∀ a, T a = ∑ j, (m j : ℂ) * phase j a)
    (heven : ∀ a, T (-a) = T a) (t : R) : m (-t) = m t := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact PairedPrime.multiplicity_neg T m hexp heven t

theorem norm_of_paired_columns {X : Type*} [Fintype X] (T : X → R → ℂ)
    (hcol : ∀ a b : R, a ≠ 0 → b ≠ 0 →
      ∑ χ, T χ a * T χ b =
        (if b = a then 13 else 0) + (if b = -a then 13 else 0))
    {t : R} (ht : t ≠ 0) :
    ∑ χ, (∑ a, difference t a * T χ a) ^ 2 = 507 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  convert PairedPrime.norm_of_paired_columns (by decide : 2 < 13) T hcol ht using 1 <;> norm_num [difference]

theorem weight_of_identity_column {X : Type*} [Fintype X] (T : X → R → ℂ)
    (d : X → ℂ) (hcol : ∀ a : R, a ≠ 0 → ∑ χ, d χ * T χ a = 0) (t : R) :
    ∑ χ, d χ * ∑ a, difference t a * T χ a = 0 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact PairedPrime.weight_of_identity_column T d hcol t

theorem integer_row_identities {X : Type*} [Fintype X] (T : X → R → ℂ)
    (m : X → R → ℕ) (d : X → ℕ)
    (hexp : ∀ χ a, T χ a = ∑ j, (m χ j : ℂ) * phase j a)
    (hcol : ∀ a b : R, a ≠ 0 → b ≠ 0 →
      ∑ χ, T χ a * T χ b =
        (if b = a then 13 else 0) + (if b = -a then 13 else 0))
    (hid : ∀ a : R, a ≠ 0 → ∑ χ, (d χ : ℂ) * T χ a = 0)
    {t : R} (ht : t ≠ 0) :
    (∑ χ, ((m χ 0 : ℤ) - m χ t) ^ 2 = 3) ∧
      (∑ χ, (d χ : ℤ) * ((m χ 0 : ℤ) - m χ t) = 0) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact PairedPrime.integer_row_identities (by decide : 2 < 13) T m d hexp hcol hid ht

end Erdos1160.Order3744
