module

public import Erdos1160.PrimeCentralizerComplement
public import Erdos1160.PrimeDoubleCosetSum

/-!
# A congruence for the dimension fixed by a centralizer complement

Sum the character of the product of a conjugate of a complement element
with a second complement element. The double-coset sum reduces modulo the
square of the Sylow prime to the normalizer. The sum of the conjugates
acts by a scalar, giving a second evaluation of the same sum.
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160.CharacterRows

variable {p : ℕ} [Fact p.Prime]

private theorem trace_residue {r t c a l : ℕ} {d v : ℤ} {z : ℂ}
    (hr : r ≡ 1 [MOD p]) (ht : ¬ p ∣ t) (hc : ¬ p ∣ c) (ha : ¬ p ∣ a)
    (hl : ¬ p ∣ l) (hz : IsIntegral ℤ z)
    (he : (d : ℂ) * (p * t * (l * (c * (a : ℂ)))) + (p : ℂ) ^ 2 * z =
      (p : ℂ) * t * r * (c * (a : ℂ)) * (l * (v : ℂ))) :
    (p : ℤ) ∣ v - (d : ℤ) := by
  have hp : p.Prime := Fact.out
  have hm : ¬ p ∣ t * c * a * l := by
    simp only [hp.dvd_mul]
    tauto
  let u : ℤ := (↑(t * c * a * l : ℕ) : ℤ) * ((r : ℤ) * v - d)
  have hh : (u : ℂ) = p * z := by
    unfold u
    push_cast
    apply mul_left_cancel₀ (by exact_mod_cast hp.ne_zero : (p : ℂ) ≠ 0)
    linear_combination -he
  have hu := int_dvd_of_integral_mul hp.pos hz hh
  have hv : (p : ℤ) ∣ (r : ℤ) * v - d :=
    ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hu).resolve_left
      (fun h => hm (Int.natCast_dvd_natCast.mp h))
  have hr' := (Nat.modEq_iff_dvd.mp hr)
  push_cast at hr'
  rw [show v - (d : ℤ) = (r * v - d) + (1 - (r : ℤ)) * v by ring]
  exact dvd_add hv (dvd_mul_of_dvd_left hr' _)

variable {G : Type*} [Group G] [Fintype G]

private theorem sum_on_normalizer (K : Subgroup G) [Fintype K] (χ : Irr G)
    (g : G) (hg : ∀ k ∈ K, g * k * g⁻¹ ∈ K) (y : K) :
    ∑ k : K, χ (g * k.val * g⁻¹ * y.val) = ∑ k : K, χ k.val := by
  let f (k : K) : K := ⟨g * k.val * g⁻¹ * y.val, K.mul_mem (hg _ k.property) y.property⟩
  have hi : Function.Injective f := by
    intro k l h
    have hh : g * k.val * g⁻¹ * y.val = g * l.val * g⁻¹ * y.val :=
      congrArg Subtype.val h
    exact Subtype.ext (mul_left_cancel (mul_right_cancel (mul_right_cancel hh)))
  exact Equiv.sum_comp (Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi))
    (fun k => χ k.val)

private theorem bi_invariant (P K : Subgroup G) (hK : K ≤ centralizer (P : Set G))
    (χ : Irr G) (g : G) (a b : P) (k y : K) :
    χ (a.val * g * b.val * k.val * (a.val * g * b.val)⁻¹ * y.val) =
      χ (g * k.val * g⁻¹ * y.val) := by
  have hb := (mem_centralizer_iff.mp (hK k.property)) b.val b.property
  have ha := (mem_centralizer_iff.mp (hK y.property)) a.val a.property
  have hb' : b.val * k.val * b.val⁻¹ = k.val := mul_inv_eq_iff_eq_mul.mpr hb
  have ha' : a.val * y.val * a.val⁻¹ = y.val := mul_inv_eq_iff_eq_mul.mpr ha
  refine Eq.trans (congrArg (fun z => χ z) ?_) (χ.toClassFunction.conj_apply _ a.val)
  calc
    _ = a.val * g * (b.val * k.val * b.val⁻¹) * g⁻¹ * a.val⁻¹ * y.val := by group
    _ = _ := by
      rw [hb']
      conv_lhs => rw [← ha']
      group

/-- If the fixed dimension is prime to `p`, a weighted integral character
sum reduces modulo `p` to the same weighted sum of the degree. -/
theorem weighted_trace_congruence (P K : Subgroup G) [Fintype K] (hP : Nat.card P = p)
    (hK : K ≤ centralizer (P : Set G))
    (hN : ∀ g ∈ normalizer (P : Set G), ∀ k ∈ K, g * k * g⁻¹ ∈ K)
    {t r : ℕ} (hNc : Nat.card (normalizer (P : Set G)) = p * t)
    (hG : Nat.card G = p * t * r) (hr : r ≡ 1 [MOD p]) (ht : ¬ p ∣ t)
    (hc : ¬ p ∣ Nat.card K) (χ : Irr G) {a : ℕ} (ha : ¬ p ∣ a)
    (hA : ∑ k : K, χ k.val = (Nat.card K : ℂ) * a)
    {Y : Type*} [Fintype Y] (y : Y → K) (hl : ¬ p ∣ Nat.card Y) {v : ℤ}
    (w : Y → ℂ) (hw : ∀ j, IsIntegral ℤ (w j)) {b : ℤ}
    (hb : ∑ j, w j = (Nat.card Y : ℂ) * b)
    (hv : ∑ j, w j * χ (y j).val = (Nat.card Y : ℂ) * v) :
    (p : ℤ) ∣ v - (χ.degreeNat : ℤ) * b := by
  classical
  let f (g : G) := ∑ j, w j * ∑ k : K, χ (g * k.val * g⁻¹ * (y j).val)
  have hf (g : G) : IsIntegral ℤ (f g) :=
    IsIntegral.sum _ fun j _ => (hw j).mul (IsIntegral.sum _ fun k _ => χ.isIntegral_apply _)
  have hinv (g : G) (a b : P) : f (a.val * g * b.val) = f g :=
    sum_congr rfl fun j _ => congrArg (w j * ·) (sum_congr rfl fun k _ =>
      bi_invariant P K hK χ g a b k (y j))
  have he (g : G) (hg : g ∈ normalizer (P : Set G)) :
      f g = (Nat.card Y * (b : ℂ)) * (Nat.card K * (a : ℂ)) := by
    unfold f
    simp only [sum_on_normalizer K χ g (hN g hg), hA, ← sum_mul, hb]
  obtain ⟨z, hz, hz'⟩ := normalizer_congruence P hP f hf hinv _ he
  have hsum : (χ.degreeNat : ℂ) * ∑ g, f g =
      Nat.card G * (Nat.card K * (a : ℂ)) * (Nat.card Y * (v : ℂ)) := by
    unfold f
    rw [sum_comm, mul_sum, ← hv, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [← mul_sum, mul_left_comm, mul_left_comm _ (w j)]
    congr 1
    rw [sum_comm, mul_sum, ← hA, mul_sum, sum_mul]
    exact sum_congr rfl fun k _ => schur_conjugate_sum χ k.val (y j).val
  rw [hz', hNc, hG] at hsum
  push_cast at hsum
  refine trace_residue hr ht hc ha hl ((isIntegral_natCast χ.degreeNat).mul hz) ?_
  push_cast
  linear_combination hsum

end Erdos1160.CharacterRows
