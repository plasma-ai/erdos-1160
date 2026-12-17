module

public import Erdos1160.ProjectiveLinearTwoOrder
public import Erdos1160.ProjectiveLinearTwoRootSubgroup
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith

/-!
# The defining-characteristic Sylow subgroups form the projective line
-/

@[expose] public section

open scoped MatrixGroups LinearAlgebra.Projectivization

namespace Erdos1160

/-- The characteristic part of the projective group order is exactly the
field order. The numerical order formula suffices. -/
theorem projective_linear_two_characteristic_part {p f q s : ℕ} (hp : p.Prime) (hf : 0 < f)
    (hq : q = p ^ f) (h4 : 4 ≤ q) (hs : 0 < s)
    (ho : s * (1 + q % 2) = q * (q ^ 2 - 1)) : ordProj[p] s = q ∧ q < s := by
  have hpq : p ∣ q := hq ▸ dvd_pow_self p hf.ne'
  have hq2 : p ∣ q ^ 2 := hpq.trans (dvd_pow_self _ (by decide : 2 ≠ 0))
  have hsq : 1 < q ^ 2 := one_lt_pow₀ (by omega) (by decide)
  have hsub := Nat.sub_add_cancel hsq.le
  have hco : ¬ p ∣ q ^ 2 - 1 := by
    intro h
    exact hp.not_dvd_one ((Nat.dvd_add_right h).mp (hsub.symm ▸ hq2))
  have hd : ¬ p ∣ 1 + q % 2 := by
    by_cases he : q % 2 = 0
    · simpa [he] using hp.not_dvd_one
    · have hodd : ¬ 2 ∣ q := by omega
      have heq : 1 + q % 2 = 2 := by omega
      rw [heq]
      exact fun h => hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h ▸ hpq)
  have hqpos : 0 < q := by omega
  have hproj := congrArg (fun n : ℕ => ordProj[p] n) ho
  rw [Nat.ordProj_mul p hs.ne' (by omega), Nat.ordProj_mul p hqpos.ne' (by omega),
    show ordProj[p] (1 + q % 2) = 1 by
      rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero],
    show ordProj[p] (q ^ 2 - 1) = 1 by
      rw [Nat.factorization_eq_zero_of_not_dvd hco, pow_zero],
    show ordProj[p] q = q by rw [hq, Nat.ordProj_self_pow hp], mul_one, mul_one] at hproj
  refine ⟨hproj, ?_⟩
  by_contra! h
  have hu := Nat.mul_le_mul h (show 1 + q % 2 ≤ 2 by omega)
  have hlo : 2 < q ^ 2 - 1 := by nlinarith [Nat.mul_le_mul_right q h4, hsub]
  exact (Nat.mul_lt_mul_of_pos_left hlo hqpos).not_ge (ho ▸ hu)

/-- The projective line over a finite field is in bijection with the
Sylow subgroups for the defining characteristic. -/
noncomputable def projectiveLinearTwoEquivSylowOfFieldOrder (F : Type*) [Field F] [Finite F]
    {p f : ℕ} [Fact p.Prime] (hf : 0 < f) (hq : Nat.card F = p ^ f) (h4 : 4 ≤ Nat.card F) :
    ℙ F (Fin 2 → F) ≃ Sylow p PSL(2, F) := by
  have h := projective_linear_two_characteristic_part Fact.out hf hq h4 Nat.card_pos
    (card_projective_linear_two_mul_denominator F)
  exact projectiveLinearTwoSylowLineEquiv F h4 h.1 h.2

theorem projectiveLinearTwoEquivSylowOfFieldOrder_smul (F : Type*) [Field F] [Finite F]
    {p f : ℕ} [Fact p.Prime] (hf : 0 < f) (hq : Nat.card F = p ^ f) (h4 : 4 ≤ Nat.card F)
    (g : PSL(2, F)) (x : ℙ F (Fin 2 → F)) :
    projectiveLinearTwoEquivSylowOfFieldOrder F hf hq h4 (g • x) =
      g • projectiveLinearTwoEquivSylowOfFieldOrder F hf hq h4 x := by
  apply Sylow.ext
  exact (PSL2.Iwasawa (F := F)).is_conj g x

end Erdos1160
