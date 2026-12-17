module

public import Erdos1160.BinaryCoreFreeQuotientCount
public import Erdos1160.FixedSylowQuotientCount

import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.SolvableOddCoreQuotient
import Mathlib.Data.Nat.Choose.Factorization

/-!
# Group counts from the Sylow two group and the core-free quotient
-/

@[expose] public section

open Finset

namespace Erdos1160

local instance relativeBinaryCoreCountPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def HasEpiAndSylowModel (A Q E : FiniteGrp.{0}) : Prop :=
  ∃ f : E →* Q, Function.Surjective f ∧ ∃ P : Sylow 2 E, Nonempty (A ≃* P)

private def HasCoreFreeQuotientAndSylowModel (A E : FiniteGrp.{0}) (u q : ℕ) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ u * q ∧
    (∀ P : Sylow 2 Q, P.normalCore = ⊥) ∧ HasEpiAndSylowModel A Q E

private theorem count_fixed_sylow_by_restricted_quotient (A : FiniteGrp.{0})
    (C : FiniteGrp.{0} → Prop) (k n B : ℕ)
    (hcount : ∀ Q : FiniteGrp.{0}, Nat.card Q = k → C Q → gWith (HasEpiAndSylowModel A Q) n ≤ B) :
    gWith (fun E => ∃ Q : FiniteGrp.{0}, Nat.card Q = k ∧ C Q ∧ HasEpiAndSylowModel A Q E) n ≤ gWith C k * B := by
  classical
  let I := classesWith C k
  let X := classesWith (fun E => ∃ Q : FiniteGrp.{0}, Nat.card Q = k ∧ C Q ∧ HasEpiAndSylowModel A Q E) n
  have hrep (i : I) : ∃ Q : FiniteGrp.{0}, Nat.card Q = k ∧ C Q ∧ cls Q = i.val := by
    obtain ⟨Q, ⟨hQ, hC⟩, hcls⟩ := i.property
    exact ⟨Q, hQ, hC, hcls⟩
  choose Q hQ hC hcls using hrep
  let Y (i : I) := classesWith (HasEpiAndSylowModel A (Q i)) n
  have hcover (x : X) : ∃ i : I, x.val ∈ Y i := by
    obtain ⟨E, ⟨hE, Q₀, hQ₀, hC₀, f, hf, P, hP⟩, hx⟩ := x.property
    let i : I := ⟨cls Q₀, Q₀, ⟨hQ₀, hC₀⟩, rfl⟩
    obtain ⟨e⟩ := (cls_eq_iff _ _).mp (hcls i).symm
    exact ⟨i, E, ⟨hE, e.toMonoidHom.comp f, e.surjective.comp hf, P, hP⟩, hx⟩
  let code (x : X) : Σ i : I, Y i := ⟨(hcover x).choose, x.val, (hcover x).choose_spec⟩
  have hcode : Function.Injective code := fun _ _ h => Subtype.ext
    (congrArg (fun x : Σ i : I, Y i => x.2.val) h)
  let : Finite I := classesWith_finite _ _
  let : Fintype I := Fintype.ofFinite I
  let : ∀ i : I, Finite (Y i) := fun _ => classesWith_finite _ _
  have hB (i : I) : Nat.card (Y i) ≤ B :=
    hcount (Q i) (hQ i) (hC i)
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card (Σ i : I, Y i) := Nat.card_le_card_of_injective code hcode
    _ = ∑ i : I, Nat.card (Y i) := Nat.card_sigma
    _ ≤ ∑ _ : I, B := Finset.sum_le_sum fun i _ => hB i
    _ = Nat.card I * B := by
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_eq_nat_card, Nat.cast_id]

private theorem count_fixed_sylow_by_core_free_quotient (A : FiniteGrp.{0})
    {a u q : ℕ} (hA : Nat.card A = 2 ^ a) (hq : Odd q) (hu : u ≤ a) :
    gWith (fun E => HasCoreFreeQuotientAndSylowModel A E u q) (2 ^ a * q) ≤
      q.factorial ^ (u + q.primeFactorsList.length) *
        2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length) := by
  exact (count_fixed_sylow_by_restricted_quotient A (fun Q => ∀ P : Sylow 2 Q, P.normalCore = ⊥)
    (2 ^ u * q) (2 ^ a * q) _
    (fun Q hQ _ => gWith_le_of_fixed_sylow_two_and_quotient A Q hA hQ hq hu)).trans
    (Nat.mul_le_mul_right _ (gWith_binary_core_free_le_factorial_pow (u := u) hq))

private theorem two_pow_exponent_le_of_dvd_factorial {u q : ℕ} (h : 2 ^ u ∣ q.factorial) : u ≤ q := by
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero q)).mp h
  exact hle.trans (by simpa using Nat.factorization_factorial_le_div_pred Nat.prime_two q)

/-- Count a group by its Sylow two model, its core-free quotient and the
outer actions left after fixing the marked Sylow restriction. -/
theorem g_two_pow_mul_odd_relative_binary_core_le {a q : ℕ} (hq : Odd q) :
    g (2 ^ a * q) ≤ g (2 ^ a) *
      ∑ u ∈ range (min a q + 1), q.factorial ^ (u + q.primeFactorsList.length) *
        2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length) := by
  classical
  let P (u : Fin (min a q + 1)) (E : FiniteGrp.{0}) :=
    ∃ A : FiniteGrp.{0}, Nat.card A = 2 ^ a ∧ HasCoreFreeQuotientAndSylowModel A E u q
  have hcover (E : FiniteGrp.{0}) (hE : Nat.card E = 2 ^ a * q) :
      ∃ u, P u E := by
    let T : Sylow 2 E := default
    obtain ⟨u, hua, hQ, hdvd⟩ := exists_card_sylow_core_quotient T hE hq.not_two_dvd_nat
    have huq := two_pow_exponent_le_of_dvd_factorial ((dvd_mul_right (2 ^ u) q).trans hdvd)
    have hT := (sylow_card_index_of_card_eq_prime_pow_mul T hE hq.not_two_dvd_nat).1
    let Q := FiniteGrp.of (E ⧸ T.normalCore)
    have hQcore (U : Sylow 2 Q) : U.normalCore = ⊥ :=
      @normal_pgroup_eq_bot_sylowCore_quotient E _ 2 _ T U.normalCore
        U.toSubgroup.normalCore_normal (U.isPGroup'.to_le U.normalCore_le)
    exact ⟨⟨u, Nat.lt_succ_of_le (le_min hua huq)⟩, FiniteGrp.of T, hT, Q, hQ, hQcore,
      QuotientGroup.mk' T.normalCore, QuotientGroup.mk'_surjective _, T, ⟨MulEquiv.refl _⟩⟩
  have hcount (u : Fin (min a q + 1)) :
      gWith (P u) (2 ^ a * q) ≤ g (2 ^ a) * (q.factorial ^ ((u : ℕ) + q.primeFactorsList.length) *
        2 ^ (a * (u : ℕ) + (a - (u : ℕ)) ^ 2 * q.primeFactors.card +
          2 * (a - (u : ℕ)) * q.primeFactorsList.length)) := by
    apply gWith_by_kernel_le
    · rintro A A' E e ⟨Q, hQ, hcore, f, hf, T, ⟨j⟩⟩
      exact ⟨Q, hQ, hcore, f, hf, T, ⟨e.trans j⟩⟩
    · intro A hA
      exact count_fixed_sylow_by_core_free_quotient A hA hq
        ((Nat.le_of_lt_succ u.isLt).trans (min_le_left _ _))
  have hg : g (2 ^ a * q) = gWith (fun _ => True) (2 ^ a * q) := by simp [g, gWith]
  rw [hg]
  apply (Higman.gWith_le_sum_of_order_cover P (fun E hE _ => hcover E hE)).trans
  refine (sum_le_sum (fun u _ => hcount u)).trans_eq ?_
  rw [← mul_sum]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun u => q.factorial ^ (u + q.primeFactorsList.length) *
    2 ^ (a * u + (a - u) ^ 2 * q.primeFactors.card + 2 * (a - u) * q.primeFactorsList.length))
    (min a q + 1)

end Erdos1160

/-- info: 'Erdos1160.g_two_pow_mul_odd_relative_binary_core_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_two_pow_mul_odd_relative_binary_core_le
