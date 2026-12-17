module

public import Erdos1160.OddHolomorphCensus
public import Erdos1160.BoundedOddHallCoreCount
public import Erdos1160.SizedOuterFrattiniCount
import all Erdos1160.RelativeBinaryCoreCount
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # Lifting an odd holomorph census through the actual binary core -/

@[expose] public section

open Finset

namespace Erdos1160

/-- Count lifts of an arbitrary family of canonical quotients using a uniform bound on its class count. -/
theorem gWith_binary_core_terminal_le_of_sized_census {a q c : ℕ} (hq : Odd q) (C : FiniteGrp.{0} → Prop)
    (hc : ∀ u ≤ a, gWith C (2 ^ u * q) ≤ c) :
    gWith (HasBinaryCoreTerminalIn C) (2 ^ a * q) ≤
      g (2 ^ a) * ((min a q + 1) * c * (2 ^ (a ^ 2) * (3 * q) ^ a)) := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let w := 2 ^ (a ^ 2) * (3 * q) ^ a
  let P (u : Fin (min a q + 1)) (E : FiniteGrp.{0}) := ∃ A : FiniteGrp.{0}, Nat.card A = 2 ^ a ∧
    ∃ D : FiniteGrp.{0}, Nat.card D = 2 ^ (u : ℕ) * q ∧ C D ∧ HasEpiAndSylowModel A D E
  have hcover (E : FiniteGrp.{0}) (hE : Nat.card E = 2 ^ a * q) (h : HasBinaryCoreTerminalIn C E) : ∃ u, P u E := by
    obtain ⟨T, hC⟩ := h
    obtain ⟨u, hua, hD, hd⟩ := exists_card_sylow_core_quotient T hE hq.not_two_dvd_nat
    have hu := two_pow_exponent_le_of_dvd_factorial ((dvd_mul_right (2 ^ u) q).trans hd)
    exact ⟨⟨u, Nat.lt_succ_of_le (le_min hua hu)⟩, FiniteGrp.of T,
      (sylow_card_index_of_card_eq_prime_pow_mul T hE hq.not_two_dvd_nat).1, FiniteGrp.of (E ⧸ T.normalCore), hD,
      hC, QuotientGroup.mk' T.normalCore, QuotientGroup.mk'_surjective _, T, ⟨MulEquiv.refl _⟩⟩
  have hcount (u : Fin (min a q + 1)) : gWith (P u) (2 ^ a * q) ≤ g (2 ^ a) * (c * w) := by
    have hua := (Nat.le_of_lt_succ u.isLt).trans (min_le_left _ _)
    apply gWith_by_kernel_le
    · rintro A A' E e ⟨D, hD, hh, f, hf, T, ⟨j⟩⟩
      exact ⟨D, hD, hh, f, hf, T, ⟨e.trans j⟩⟩
    · intro A hA
      have hf (D : FiniteGrp.{0}) (hD : Nat.card D = 2 ^ (u : ℕ) * q) (_ : C D) :
          gWith (HasEpiAndSylowModel A D) (2 ^ a * q) ≤ w := by
        apply (gWith_fixed_binary_model_le_sized A D hA hD hq hua).trans
        have hbin : a * (u : ℕ) + (a - (u : ℕ)) ^ 2 ≤ a ^ 2 := by
          rw [pow_two, pow_two]
          calc
            _ ≤ a * u + a * (a - u) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le ..)) _
            _ = _ := by rw [← mul_add, show u.val + (a - u.val) = a by omega]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hbin)
          (Nat.pow_le_pow_right (Nat.mul_pos (by decide) hq.pos) (Nat.sub_le ..))
      exact (count_fixed_sylow_by_restricted_quotient A C (2 ^ u.val * q) (2 ^ a * q) w hf).trans
        (Nat.mul_le_mul_right w (hc u hua))
  calc
    _ ≤ ∑ u, gWith (P u) (2 ^ a * q) := Higman.gWith_le_sum_of_order_cover P hcover
    _ ≤ ∑ _ : Fin (min a q + 1), g (2 ^ a) * (c * w) := sum_le_sum fun u _ => hcount u
    _ = _ := by simp [w]; ring

/-- Isomorphism classes with a faithful odd holomorph model for their actual core quotient have this logarithmic cost. -/
theorem gWith_binary_core_odd_holomorph_le {a q : ℕ} (hq : Odd q) :
    gWith (HasBinaryCoreTerminalIn (HasOddHolomorphModel q)) (2 ^ a * q) ≤
      let s := q.log2 + 1
      g (2 ^ a) * 2 ^ (a + (s + (s ^ 3 + 2 * s ^ 2) + s * (s + 1) * (a + s)) + (a ^ 2 + a * (s + 2))) := by
  let s := q.log2 + 1
  let z := s + (s ^ 3 + 2 * s ^ 2) + s * (s + 1) * (a + s)
  have hqcount (u : ℕ) (hu : u ≤ a) : gWith (HasOddHolomorphModel q) (2 ^ u * q) ≤ 2 ^ z := by
    apply (gWith_odd_holomorph_model_le hq).trans (Nat.pow_le_pow_right (by decide) _)
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right hu s)) _
  apply (gWith_binary_core_terminal_le_of_sized_census hq _ hqcount).trans (Nat.mul_le_mul_left _ _)
  have hcard : min a q + 1 ≤ 2 ^ a := (Nat.add_le_add_right (min_le_left _ _) 1).trans (Nat.lt_two_pow_self (n := a))
  have hthree : 3 * q ≤ 2 ^ (s + 2) := by
    rw [pow_add, Nat.mul_comm (2 ^ s)]
    exact Nat.mul_le_mul (by decide : 3 ≤ 2 ^ 2) (Nat.lt_log2_self (n := q)).le
  have hmarked : (3 * q) ^ a ≤ 2 ^ (a * (s + 2)) := by
    rw [Nat.mul_comm a, pow_mul]
    exact Nat.pow_le_pow_left hthree _
  change _ ≤ 2 ^ (a + z + (a ^ 2 + a * (s + 2)))
  conv_rhs => rw [pow_add, pow_add 2 a z, pow_add 2 (a ^ 2)]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ hcard) (Nat.mul_le_mul_left _ hmarked)

end Erdos1160

/-- info: 'Erdos1160.gWith_binary_core_odd_holomorph_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_binary_core_odd_holomorph_le
