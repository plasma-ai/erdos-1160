module

public import Erdos1160.VariableOddCoreCount
public import Erdos1160.MarkedBinaryCoreKernelCount
import all Erdos1160.RelativeBinaryCoreCount
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # The surviving canonical quotient exponent in variable odd-part rows -/

@[expose] public section

open Finset

namespace Erdos1160

/-- Marking the actual quotient of the Sylow group reduces the permutation cost to its actual exponent. -/
theorem gWith_actual_binary_quotient_exponents_le {a q : ℕ} (hq : Odd q) (s : Finset ℕ) :
    gWith (HasBinaryCoreExponentIn s) (2 ^ a * q) ≤ g (2 ^ a) *
      ∑ u ∈ (range (min a q + 1)).filter (· ∈ s),
        (2 ^ (a * (a - u) + u * q) * q.factorial ^ q.primeFactorsList.length) *
          (2 ^ (a * u + (a - u) ^ 2) * (3 * q) ^ (a - u)) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S := (range (min a q + 1)).filter (· ∈ s)
  let P (u : S) (E : FiniteGrp.{0}) := ∃ A : FiniteGrp.{0}, Nat.card A = 2 ^ a ∧
    ∃ D : FiniteGrp.{0}, Nat.card D = 2 ^ (u : ℕ) * q ∧ HasCoreFreeBinarySylowImage A D ∧ HasEpiAndSylowModel A D E
  have hcover (E : FiniteGrp.{0}) (hE : Nat.card E = 2 ^ a * q) (he : HasBinaryCoreExponentIn s E) : ∃ u : S, P u E := by
    obtain ⟨T, ht⟩ := he
    obtain ⟨u, hua, hD, hdvd⟩ := exists_card_sylow_core_quotient T hE hq.not_two_dvd_nat
    have huq := two_pow_exponent_le_of_dvd_factorial ((dvd_mul_right (2 ^ u) q).trans hdvd)
    have hfac : (Nat.card (E ⧸ T.normalCore)).factorization 2 = u := by
      rw [hD, Nat.factorization_mul (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0)) hq.pos.ne',
        Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd hq.not_two_dvd_nat, add_zero]
    let π := QuotientGroup.mk' T.normalCore
    let B := T.mapSurjective (QuotientGroup.mk'_surjective T.normalCore)
    let f : T →* B := (π.comp T.toSubgroup.subtype).codRestrict B.toSubgroup (fun x => Subgroup.mem_map_of_mem _ x.2)
    have hf : Function.Surjective f := by
      intro x
      obtain ⟨y, hy, hxy⟩ := x.2
      exact ⟨⟨y,hy⟩, Subtype.ext hxy⟩
    have hcore := @normal_pgroup_eq_bot_sylowCore_quotient E _ 2 _ T B.normalCore B.toSubgroup.normalCore_normal
      (B.isPGroup'.to_le B.normalCore_le)
    exact ⟨⟨u, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_min hua huq)), hfac ▸ ht⟩⟩,
      FiniteGrp.of T, (sylow_card_index_of_card_eq_prime_pow_mul T hE hq.not_two_dvd_nat).1,
      FiniteGrp.of (E ⧸ T.normalCore), hD, ⟨B, hcore, f, hf⟩, π, QuotientGroup.mk'_surjective _, T, ⟨MulEquiv.refl _⟩⟩
  have hcount (u : S) : gWith (P u) (2 ^ a * q) ≤ g (2 ^ a) *
      ((2 ^ (a * (a - (u : ℕ)) + (u : ℕ) * q) * q.factorial ^ q.primeFactorsList.length) *
        (2 ^ (a * (u : ℕ) + (a - (u : ℕ)) ^ 2) * (3 * q) ^ (a - (u : ℕ)))) := by
    apply gWith_by_kernel_le
    · rintro A A' E e ⟨D, hD, ⟨T, hc, f, hf⟩, ψ, hψ, B, ⟨j⟩⟩
      exact ⟨D, hD, ⟨T, hc, f.comp e.toMonoidHom, hf.comp e.surjective⟩, ψ, hψ, B, ⟨e.trans j⟩⟩
    · intro A hA
      have hu := (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp u.2).1)).trans (min_le_left _ _)
      have hh := count_fixed_sylow_by_restricted_quotient A (HasCoreFreeBinarySylowImage A)
        (2 ^ (u : ℕ) * q) (2 ^ a * q) _ (fun D hD _ => gWith_fixed_binary_model_le_sized A D hA hD hq hu)
      exact hh.trans (Nat.mul_le_mul_right _ (gWith_core_free_binary_sylow_image_le_of_quotient_exponent A hA hq hu))
  calc
    _ ≤ ∑ u : S, gWith (P u) (2 ^ a * q) := Higman.gWith_le_sum_of_order_cover P hcover
    _ ≤ _ := sum_le_sum (fun u _ => hcount u)
    _ = _ := by
      rw [← mul_sum]
      congr 1
      exact sum_coe_sort S (fun u => (2 ^ (a * (a - u) + u * q) * q.factorial ^ q.primeFactorsList.length) *
        (2 ^ (a * u + (a - u) ^ 2) * (3 * q) ^ (a - u)))

end Erdos1160
