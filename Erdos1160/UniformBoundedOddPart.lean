module

public import Erdos1160.UniformBinaryActionCount
public import Erdos1160.BoundedOddQuotientCost
public import Erdos1160.BoundedOddHallCoreTail
import all Erdos1160.FixedSylowExtensionFiber
import all Erdos1160.FixedSylowQuotientCount
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # A uniform count for every group of bounded odd part -/

@[expose] public section

open Finset Filter

namespace Erdos1160

/-- The action cost has one quadratic term for the binary kernel and one linear term for the odd part. -/
theorem gWith_fixed_binary_model_le_one_square (A D : FiniteGrp.{0}) {a u q : ℕ}
    (hA : Nat.card A = 2 ^ a) (hD : Nat.card D = 2 ^ u * q) (hq : Odd q) (hu : u ≤ a) :
    gWith (fun E => ∃ g : E →* D, Function.Surjective g ∧ ∃ T : Sylow 2 E, Nonempty (A ≃* T)) (2 ^ a * q) ≤
      2 ^ (a ^ 2 + q * a) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply (gWith_le_of_fixed_sylow_two_and_quotient_of_marked_fibers A D hA hD hq hu
    (B := 2 ^ ((a - u) ^ 2 + q * (a - u))) ?_).trans
  · rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have hbin : a * u + (a - u) ^ 2 ≤ a ^ 2 := by
      rw [pow_two, pow_two]
      calc
        _ ≤ a * u + a * (a - u) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le ..)) _
        _ = _ := by rw [← mul_add, show u + (a - u) = a by omega]
    rw [← add_assoc]
    exact Nat.add_le_add hbin (Nat.mul_le_mul_left q (Nat.sub_le ..))
  · intro N hN P E₀ _ R
    apply fixed_sylow_two_restrict_count_of_hom_bound N D hN P R
    intro ρ
    have hi := (sylow_card_index_of_card_eq_prime_pow_mul P hD hq.not_two_dvd_nat).2
    simpa only [hi] using card_outer_hom_fixed_restriction_le_one_square hN P.toSubgroup (hi.symm ▸ hq) ρ

/-- For all groups of order `2^a q`, bounded odd part incurs only one quadratic binary exponent. -/
theorem g_bounded_odd_part_le_one_square {a q Q : ℕ} (hq : Odd q) (hqQ : q ≤ Q) :
    g (2 ^ a * q) ≤ g (2 ^ a) * (boundedOddHallCoefficient Q * 2 ^ (a ^ 2 + q * a)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [show g (2 ^ a * q) = gWith (fun _ => True) (2 ^ a * q) by simp [g, gWith]]
  apply (Higman.gWith_le_of_order_cover (Q := HasBinaryCoreTerminalIn (fun _ => True))
    (fun (G : FiniteGrp.{0}) _ _ => ⟨(default : Sylow 2 G), True.intro⟩)).trans
  apply gWith_bounded_binary_core_family_le_of_uniform hq hqQ
  exact fun A D _ hA hD hu _ => gWith_fixed_binary_model_le_one_square A D hA hD hq hu

/-- The coset-action catalogue gives a computable bound for every group of order `2^a q`. -/
theorem g_bounded_odd_part_le_quotient_bits {a q Q : ℕ} (hq : Odd q) (hqQ : q ≤ Q) :
    g (2 ^ a * q) ≤ g (2 ^ a) * 2 ^ (boundedBinaryCoreQuotientBits Q + a ^ 2 + q * a) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [show g (2 ^ a * q) = gWith (fun _ => True) (2 ^ a * q) by simp [g, gWith],
    add_assoc, pow_add]
  apply (Higman.gWith_le_of_order_cover (Q := HasBinaryCoreTerminalIn (fun _ => True))
    (fun (G : FiniteGrp.{0}) _ _ => ⟨(default : Sylow 2 G), True.intro⟩)).trans
  apply gWith_bounded_binary_core_family_le_of_uniform_bits hq hqQ
  exact fun A D _ hA hD hu _ => gWith_fixed_binary_model_le_one_square A D hA hD hq hu

open Classical in
/-- All group classes on the bounded residual diagonals have vanishing relative mass. -/
theorem eventually_mul_sum_bounded_odd_part_diagonal_le {M C : ℕ} (hpower : PowerUpperBound M C) (Q L : ℕ) :
    ∀ᶠ m : ℕ in atTop, L * (∑ n ∈ Ico 1 (2 ^ m) with BoundedOddHallDiagonal Q m n, g n) ≤ g (2 ^ m) := by
  have h := eventually_mul_sum_bounded_core_diagonal_le_of_weight hpower Q L (fun q => 2 ^ q)
    (fun _ => Nat.pow_le_pow_right (by decide)) (fun _ _ => True) (by
      intro a q hq hqQ
      rw [show gWith (fun _ => True) (2 ^ a * q) = g (2 ^ a * q) by simp [g, gWith]]
      apply (g_bounded_odd_part_le_one_square hq hqQ).trans
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      rw [pow_add, ← pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega))))
  simpa only [gWith, g, and_true] using h

end Erdos1160
