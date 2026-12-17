module

public import Erdos1160.LargeOddPartCubicKernelBudget
public import Erdos1160.NilpotentOddOrderBound
public import Erdos1160.NormalSylowTwoNilpotentComplementCount

/-!
# The normal Sylow two tail with nilpotent odd complements
-/

@[expose] public section

open CategoryTheory Finset SemidirectProduct

namespace Erdos1160

/-- The number of prime factors, counted with multiplicity, bounds the
base-two exponent needed for a product of primary action counts. -/
theorem two_pow_primeFactorsList_length_le {b : ℕ} (hb : b ≠ 0) :
    2 ^ b.primeFactorsList.length ≤ b := by
  conv_rhs => rw [← Nat.prod_primeFactorsList hb]
  have h (l : List ℕ) (hl : ∀ q ∈ l, 2 ≤ q) : 2 ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons q l ih =>
      rw [List.length_cons, List.prod_cons, pow_succ, mul_comm _ 2]
      exact Nat.mul_le_mul (hl q List.mem_cons_self)
        (ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)))
  exact h _ (fun q hq => (Nat.prime_of_mem_primeFactorsList hq).two_le)

/-- Taking the product of uniformly bounded primary action counts fits the
quadratic action weight in the large odd-part estimate. -/
theorem primary_action_product_weight_le (a b : ℕ) (hb : b ≠ 0) :
    ((4 : ℕ) ^ a) ^ b.primeFactorsList.length ≤ b ^ (2 * a) := by
  calc
    _ = ((2 : ℕ) ^ b.primeFactorsList.length) ^ (2 * a) := by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl]
      simp only [← pow_mul]
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_left (two_pow_primeFactorsList_length_le hb) _

/-- A quadratic action weight suffices to absorb the large odd-part
classes with a normal Sylow two-subgroup and a nilpotent odd complement. -/
theorem mul_sum_large_normal_sylow_two_nilpotent_complement_classes_le_of_representatives
    {M C m L : ℕ} (hpower : PowerUpperBound M C) (hm : 256 ≤ m)
    (hM : 56 * M ≤ 55 * m) (hbudget : L * C ≤ 2 ^ m)
    (hB : ∀ (a b : ℕ), Odd b →
      ∀ N H : FiniteGrp.{0}, Nat.card N = 2 ^ a → Nat.card H = b → Group.IsNilpotent H →
        ∃ (I : Type) (_ : Finite I) (ψ : I → (H →* MulAut N)),
          Nat.card I ≤ b ^ (2 * a) ∧
            ∀ φ : H →* MulAut N, ∃ i, Nonempty (N ⋊[φ] H ≃* N ⋊[ψ i] H)) :
    L * (∑ n ∈ Ico 1 (2 ^ m) with 17 ≤ oddPart n,
      gWith (HasNormalSylowTwoWithNilpotentComplement (oddPart n)) n) ≤ g (2 ^ m) := by
  apply mul_sum_large_classes_le_of_cubic_kernel_bound hpower _ hm hM hbudget
  intro a b _ hb
  have hoddPart : oddPart (b * 2 ^ a) = b := by
    rw [mul_comm b _, oddPart, Nat.ordCompl_pow_mul_of_not_dvd a Nat.prime_two hb.not_two_dvd_nat]
  rw [hoddPart, mul_comm b]
  have hcount := normal_sylow_two_nilpotent_complement_classes_le_of_representatives
    a b (b ^ (2 * a)) hb (hB a b hb)
  have hkernel := gWith_nilpotent_le_log_cubic hb
  calc
    _ ≤ (g (2 ^ a) : ℝ) * ((gWith (fun H => Group.IsNilpotent H) b : ℝ) *
        (b : ℝ) ^ (2 * a)) := by exact_mod_cast hcount
    _ ≤ (g (2 ^ a) : ℝ) * ((2 : ℝ) ^ ((Real.logb 2 b) ^ 3 / 15) *
        (b : ℝ) ^ (2 * a)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkernel (by positivity)) (by positivity)
    _ = _ := by ring

end Erdos1160

/-- info: 'Erdos1160.mul_sum_large_normal_sylow_two_nilpotent_complement_classes_le_of_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.mul_sum_large_normal_sylow_two_nilpotent_complement_classes_le_of_representatives
