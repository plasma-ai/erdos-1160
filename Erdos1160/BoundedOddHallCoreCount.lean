module

public import Erdos1160.RelativeBinaryCoreCount
import all Erdos1160.RelativeBinaryCoreCount
import Erdos1160.FixedSylowQuotientCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import OddOrder.FeitThompson

/-! # Counting arbitrary binary-core quotients with an odd Hall subgroup -/

@[expose] public section

open Finset

namespace Erdos1160

local instance boundedOddHallCorePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- An odd Hall subgroup in the quotient by the normal binary core. -/
def HasOddHallInBinaryCore (q : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ T : Sylow 2 E, ∃ H : Subgroup (E ⧸ T.normalCore), Nat.card H = q

/-- A bounded odd part gives a fixed set of possible core-free quotient orders. -/
noncomputable def boundedOddHallCoefficient (Q : ℕ) : ℕ :=
  (Q + 1) * (range (2 ^ Q * Q + 1)).sup g

/-- The actual quotient by a Sylow two core belongs to the specified family. -/
def HasBinaryCoreTerminalIn (C : FiniteGrp.{0} → Prop) (E : FiniteGrp.{0}) : Prop :=
  ∃ T : Sylow 2 E, C (FiniteGrp.of (E ⧸ T.normalCore))

/-- A uniform marked-Sylow bound and a bound for core-free quotients count the whole quotient family. -/
theorem gWith_bounded_binary_core_family_le_of_uniform_of_core_free_count {a q Q : ℕ} (hq : Odd q) (hqQ : q ≤ Q)
    (C : FiniteGrp.{0} → Prop) (B w : ℕ)
    (hbound : ∀ u ≤ q, gWith (fun D => ∀ T : Sylow 2 D, T.normalCore = ⊥) (2 ^ u * q) ≤ B)
    (hfixed : ∀ (A D : FiniteGrp.{0}) (u : ℕ), Nat.card A = 2 ^ a → Nat.card D = 2 ^ u * q → u ≤ a → C D →
      gWith (fun E => ∃ g : E →* D, Function.Surjective g ∧ ∃ T : Sylow 2 E, Nonempty (A ≃* T)) (2 ^ a * q) ≤
        w) :
    gWith (HasBinaryCoreTerminalIn C) (2 ^ a * q) ≤
      g (2 ^ a) * (((Q + 1) * B) * w) := by
  classical
  let C' (D : FiniteGrp.{0}) := C D ∧ ∀ T : Sylow 2 D, T.normalCore = ⊥
  let P (u : Fin (min a q + 1)) (E : FiniteGrp.{0}) := ∃ A : FiniteGrp.{0}, Nat.card A = 2 ^ a ∧
    ∃ D : FiniteGrp.{0}, Nat.card D = 2 ^ (u : ℕ) * q ∧ C' D ∧ HasEpiAndSylowModel A D E
  have hcover (E : FiniteGrp.{0}) (hE : Nat.card E = 2 ^ a * q) (h : HasBinaryCoreTerminalIn C E) : ∃ u, P u E := by
    obtain ⟨T, hC⟩ := h
    obtain ⟨u, hua, hD, hd⟩ := exists_card_sylow_core_quotient T hE hq.not_two_dvd_nat
    have hu := two_pow_exponent_le_of_dvd_factorial ((dvd_mul_right (2 ^ u) q).trans hd)
    have hcore (U : Sylow 2 (E ⧸ T.normalCore)) : U.normalCore = ⊥ :=
      @normal_pgroup_eq_bot_sylowCore_quotient E _ 2 _ T U.normalCore
        U.toSubgroup.normalCore_normal (U.isPGroup'.to_le U.normalCore_le)
    exact ⟨⟨u, Nat.lt_succ_of_le (le_min hua hu)⟩, FiniteGrp.of T,
      (sylow_card_index_of_card_eq_prime_pow_mul T hE hq.not_two_dvd_nat).1, FiniteGrp.of (E ⧸ T.normalCore), hD,
      ⟨hC, hcore⟩, QuotientGroup.mk' T.normalCore, QuotientGroup.mk'_surjective _, T, ⟨MulEquiv.refl _⟩⟩
  have hcount (u : Fin (min a q + 1)) : gWith (P u) (2 ^ a * q) ≤ g (2 ^ a) * (B * w) := by
    have hum := Nat.le_of_lt_succ u.isLt
    have hua := hum.trans (min_le_left _ _)
    have huq := hum.trans (min_le_right _ _)
    apply gWith_by_kernel_le
    · rintro A A' E e ⟨D, hD, hh, f, hf, T, ⟨j⟩⟩
      exact ⟨D, hD, hh, f, hf, T, ⟨e.trans j⟩⟩
    · intro A hA
      have hf (D : FiniteGrp.{0}) (hD : Nat.card D = 2 ^ (u : ℕ) * q) (hh : C' D) :
          gWith (HasEpiAndSylowModel A D) (2 ^ a * q) ≤ w := by
        exact hfixed A D u hA hD hua hh.1
      have hgroups := count_fixed_sylow_by_restricted_quotient A C' (2 ^ u.val * q) (2 ^ a * q) w hf
      have hc : gWith C' (2 ^ u.val * q) ≤ B :=
        (Higman.gWith_le_of_order_cover (fun _ _ hh => hh.2)).trans (hbound u huq)
      exact hgroups.trans (Nat.mul_le_mul_right w hc)
  calc
    _ ≤ ∑ u, gWith (P u) (2 ^ a * q) := Higman.gWith_le_sum_of_order_cover P hcover
    _ ≤ ∑ _ : Fin (min a q + 1), g (2 ^ a) * (B * w) := sum_le_sum fun u _ => hcount u
    _ = (min a q + 1) * (g (2 ^ a) * (B * w)) := by simp
    _ ≤ (Q + 1) * (g (2 ^ a) * (B * w)) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

/-- A uniform bound for one marked Sylow model gives the order count for the whole quotient family. -/
theorem gWith_bounded_binary_core_family_le_of_uniform {a q Q : ℕ} (hq : Odd q) (hqQ : q ≤ Q)
    (C : FiniteGrp.{0} → Prop) (w : ℕ)
    (hfixed : ∀ (A D : FiniteGrp.{0}) (u : ℕ), Nat.card A = 2 ^ a → Nat.card D = 2 ^ u * q → u ≤ a → C D →
      gWith (fun E => ∃ g : E →* D, Function.Surjective g ∧ ∃ T : Sylow 2 E, Nonempty (A ≃* T)) (2 ^ a * q) ≤
        w) :
    gWith (HasBinaryCoreTerminalIn C) (2 ^ a * q) ≤
      g (2 ^ a) * (boundedOddHallCoefficient Q * w) := by
  apply gWith_bounded_binary_core_family_le_of_uniform_of_core_free_count hq hqQ C
  · intro u hu
    have hsize : 2 ^ u * q ≤ 2 ^ Q * Q := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (hu.trans hqQ)) hqQ
    exact (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite _)).trans
      (Finset.le_sup (f := g) (mem_range.mpr (Nat.lt_succ_of_le hsize)))
  · exact hfixed

/-- A uniform bound for one marked Sylow model gives the order count for the whole quotient family. -/
theorem gWith_bounded_binary_core_family_le {a q Q : ℕ} (hq : Odd q) (hqQ : q ≤ Q)
    (C : FiniteGrp.{0} → Prop)
    (hfixed : ∀ (A D : FiniteGrp.{0}) (u : ℕ), Nat.card A = 2 ^ a → Nat.card D = 2 ^ u * q → u ≤ a → C D →
      gWith (fun E => ∃ g : E →* D, Function.Surjective g ∧ ∃ T : Sylow 2 E, Nonempty (A ≃* T)) (2 ^ a * q) ≤
        2 ^ (a * u + (a - u) ^ 2) * q ^ (2 * (a - u))) :
    gWith (HasBinaryCoreTerminalIn C) (2 ^ a * q) ≤
      g (2 ^ a) * (boundedOddHallCoefficient Q * (2 ^ (a ^ 2) * q ^ (2 * a))) := by
  apply gWith_bounded_binary_core_family_le_of_uniform hq hqQ C
  intro A D u hA hD hua hh
  apply (hfixed A D u hA hD hua hh).trans
  have hbin : a * u + (a - u) ^ 2 ≤ a ^ 2 := by
    rw [pow_two, pow_two]
    calc
      _ ≤ a * u + a * (a - u) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le ..)) _
      _ = _ := by rw [← mul_add, show u + (a - u) = a by omega]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hbin)
    (Nat.pow_le_pow_right hq.pos (Nat.mul_le_mul_left 2 (Nat.sub_le ..)))

/-- A single conjugator records all odd Sylow restrictions when the quotient has an odd Hall subgroup. -/
theorem gWith_bounded_odd_hall_core_le {a q Q : ℕ} (hq : Odd q) (hqQ : q ≤ Q) :
    gWith (HasOddHallInBinaryCore q) (2 ^ a * q) ≤
      g (2 ^ a) * (boundedOddHallCoefficient Q * (2 ^ (a ^ 2) * q ^ (2 * a))) := by
  apply gWith_bounded_binary_core_family_le hq hqQ (fun D => ∃ H : Subgroup D, Nat.card H = q)
  rintro A D u hA hD hua ⟨H, hH⟩
  let : Group.IsSolvable H := OddOrder.feitThompson (G := H) (hH.symm ▸ hq)
  exact gWith_le_of_fixed_sylow_two_and_solvable_hall_quotient A D hA hD hq hua H hH

end Erdos1160
