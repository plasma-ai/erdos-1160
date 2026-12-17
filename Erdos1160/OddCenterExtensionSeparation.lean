module

public import Erdos1160.BinaryCoreMixedActionTail
import all Erdos1160.OddPrimeActionBudget
import Mathlib.Data.Nat.Prime.Factorial

/-! # A prime divisor obstruction to a faithful matrix and permutation pair -/

public section

namespace Erdos1160

/-- If a prime in the odd part divides none of the allowed matrix groups, its supplementary degree is at least the prime. -/
theorem not_binaryCoreMixedActionClass_of_matrix_prime_obstruction {m n p : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G = n) (hp : p.Prime) (hdvd : p ∣ oddPart n)
    (hmat : ∀ d ≤ n.factorization 2, ¬ p ∣ Nat.card (MulAut (Multiplicative (Fin d → ZMod 2))))
    (hbudget : binaryCoreMatrixBudget (n.factorization 2) (m - (n.factorization 2 + 1)) < p) :
    ¬ BinaryCoreMixedActionClass m n G := by
  rintro ⟨_,P,d,hd,e,he,f,hf⟩
  let V := Multiplicative (Fin d → ZMod 2)
  let : Finite (MulAut V) := Finite.of_injective (fun j : MulAut V => (j : V → V)) DFunLike.coe_injective
  have ho := odd_oddPart (show n ≠ 0 by rw [← hG]; exact Nat.card_pos.ne')
  obtain ⟨u,_,hD,_⟩ := exists_card_sylow_core_quotient P (hG.trans (two_pow_mul_oddPart n).symm) ho.not_two_dvd_nat
  have hdiv : p ∣ Nat.card (MulAut V × Equiv.Perm (Fin e)) := by
    apply Dvd.dvd.trans _ (Subgroup.card_dvd_of_injective f hf)
    change p ∣ Nat.card (G ⧸ P.normalCore)
    rw [hD]
    exact hdvd.trans (dvd_mul_left ..)
  rw [Nat.card_prod,Nat.card_perm,Nat.card_fin] at hdiv
  rcases hp.dvd_mul.mp hdiv with h | h
  · exact hmat d hd h
  · exact hbudget.not_ge ((hp.dvd_factorial.mp h).trans ((Nat.le_succ e).trans ((Nat.le_add_right ..).trans he)))

/-- A prime larger than both available permutation degrees excludes the combined matrix and permutation census. -/
theorem not_binaryCoreMixedActionClass_of_large_prime {m n p : ℕ} {G : FiniteGrp.{0}}
    (hG : Nat.card G = n) (hp : p.Prime) (hdvd : p ∣ oddPart n)
    (hmat : 2 ^ n.factorization 2 < p)
    (hbudget : binaryCoreMatrixBudget (n.factorization 2) (m - (n.factorization 2 + 1)) < p) :
    ¬ BinaryCoreMixedActionClass m n G := by
  apply not_binaryCoreMixedActionClass_of_matrix_prime_obstruction hG hp hdvd _ hbudget
  intro d hd h
  let V := Multiplicative (Fin d → ZMod 2)
  let : Finite (MulAut V) := Finite.of_injective (fun j : MulAut V => (j : V → V)) DFunLike.coe_injective
  have hv : Nat.card V = 2 ^ d := by
    change Nat.card (Fin d → ZMod 2) = _
    rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod]
  have hA : Nat.card (MulAut V) ∣ (2^d).factorial := by
    have hi : Function.Injective (MulAut.toPerm V) := fun _ _ h =>
      MulEquiv.ext (fun x => congrArg (fun j : Equiv.Perm V => j x) h)
    simpa only [Nat.card_perm,hv] using Subgroup.card_dvd_of_injective (MulAut.toPerm V) hi
  exact hmat.not_ge ((hp.dvd_factorial.mp (h.trans hA)).trans (Nat.pow_le_pow_right (by decide) hd))

end Erdos1160

/-- info: 'Erdos1160.not_binaryCoreMixedActionClass_of_large_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.not_binaryCoreMixedActionClass_of_large_prime
