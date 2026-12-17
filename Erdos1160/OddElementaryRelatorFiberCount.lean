module

public import Erdos1160.AbelianExtensionSylowCount
public import Erdos1160.PrimeMatrixActionCount
public import Erdos1160.SolvableOddOrderCubicBound
public import Erdos1160.SylowActionCount
import Mathlib.Data.Nat.Choose.Cast

@[expose] public section

open Finset CategoryTheory

namespace Erdos1160

/-- The normalized action count and the restricted triangular defects give
the elementary abelian extension bound for a fixed quotient. -/
theorem gWith_elementary_abelian_extensions_le_relator_exponent {p r : ℕ} (hp : p.Prime)
    (Q : FiniteGrp.{0}) :
    (gWith (fun E => Nonempty (GroupExtension (ElementaryAbelianCoordinates p r) E Q))
      (p ^ r * Nat.card Q) : ℝ) ≤ (p : ℝ) ^ oddElementaryRelatorExponent (Nat.card Q) p r := by
  let : Fact p.Prime := ⟨hp⟩
  let N := ElementaryAbelianCoordinates p r
  let a := (Nat.card Q).factorization p
  let z := ∑ q ∈ (Nat.card Q).primeFactors.erase p, (Nat.card Q).factorization q
  let : Finite (MulAut N) :=
    Finite.of_injective (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  let P : Sylow p Q := default
  let T : Sylow p (MulAut N) := default
  let A : Set (Q →* MulAut N) := {φ | ∀ x : P, φ x ∈ T}
  have hN : Nat.card N = p ^ r := by
    change Nat.card (Fin r → ZMod p) = _
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hindex : (Nat.card N).Coprime P.index := by
    rw [hN]
    exact (hp.coprime_pow_of_not_dvd P.not_dvd_index).symm
  have hcover (E : FiniteGrp.{0}) (S : GroupExtension N E Q) :
      ∃ e : MulAut N, (MulAut.conj e).toMonoidHom.comp S.quotientAction ∈ A := by
    obtain ⟨e, he⟩ := exists_conj_normalized_sylow_action P T S.quotientAction
    exact ⟨e, he⟩
  have hAction : Nat.card A ≤ p ^ (r.choose 2 * a + r * r * z) := by
    apply (card_sylow_normalized_actions_le P T).trans
    rw [card_sylow_mulAut_prime_coordinates T, pow_add, pow_mul, pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left card_mulAut_prime_coordinates_le _)
  have hraw := gWith_abelian_extension_le_of_action_cover N Q P.toSubgroup
    P.card_eq_multiplicity hindex A hcover
  rw [hN] at hraw
  let cost := r.choose 2 * a + r * r * z + r * (a + 1).choose 2
  have hnatural : gWith (fun E => Nonempty (GroupExtension N E Q))
      (p ^ r * Nat.card Q) ≤ p ^ cost := by
    refine hraw.trans ((Nat.mul_le_mul_right _ hAction).trans_eq ?_)
    dsimp [cost]
    rw [← pow_mul, ← pow_add]
  have hcast : (cost : ℝ) = oddElementaryRelatorExponent (Nat.card Q) p r := by
    change (r.choose 2 * a + r * r * z + r * (a + 1).choose 2 : ℕ) =
      (a : ℝ) * r * (a + r) / 2 + (r : ℝ) ^ 2 * z
    push_cast
    rw [Nat.cast_choose_two, Nat.cast_choose_two]
    push_cast
    ring
  calc
    _ ≤ ((p ^ cost : ℕ) : ℝ) := by exact_mod_cast hnatural
    _ = _ := by rw [Nat.cast_pow, ← Real.rpow_natCast, hcast]

/-- The fixed-quotient relator-fibre estimate is classification free. -/
theorem oddElementaryRelatorFiberBound : OddElementaryRelatorFiberBound := by
  intro p r Q hp _ _ _ _
  exact gWith_elementary_abelian_extensions_le_relator_exponent (r := r) hp Q

end Erdos1160

/-- info: 'Erdos1160.oddElementaryRelatorFiberBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.oddElementaryRelatorFiberBound
