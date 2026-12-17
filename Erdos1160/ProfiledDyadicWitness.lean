module

public import Erdos1160.Order128WitnessGap
public import Erdos1160.BinaryPermutationProfileCount
public import Erdos1160.SmallGroupProfileFingerprint

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- A finite dyadic model with a checked fingerprint and no direct factor of order two. -/
structure ProfiledDyadicWitness (n : ℕ) (full : Bool) where
  model : FiniteGrp.{0}
  card_model : Nat.card model = 2 ^ n
  fingerprint : ℕ
  fingerprint_eq : finiteGroupFingerprint full model = fingerprint
  undoubled : ∀ H : FiniteGrp.{0}, ¬ Nonempty (H × C2 ≃* model)

theorem ProfiledDyadicWitness.distinct {n m : ℕ} {full : Bool}
    (witnesses : Fin m → ProfiledDyadicWitness n full)
    (h : Function.Injective (fun i => (witnesses i).fingerprint))
    (i j : Fin m) (e : Nonempty ((witnesses i).model ≃* (witnesses j).model)) : i = j := by
  apply h
  exact (witnesses i).fingerprint_eq.symm.trans
    ((finiteGroupFingerprint_eq_of_mulEquiv full e.some).trans (witnesses j).fingerprint_eq)

/-- Distinct checked fingerprints contribute to the dyadic gap. -/
theorem ProfiledDyadicWitness.le_gap {n m : ℕ} {full : Bool} (hn : 0 < n)
    (witnesses : Fin m → ProfiledDyadicWitness n full)
    (h : Function.Injective (fun i => (witnesses i).fingerprint)) :
    m ≤ g (2 ^ n) - g (2 ^ (n - 1)) :=
  witnesses_le_dyadic_gap hn (fun i => (witnesses i).model)
    (fun i => (witnesses i).card_model) (ProfiledDyadicWitness.distinct witnesses h)
    (fun i => (witnesses i).undoubled)

/-- A profiled witness with an obstruction to central elementary squares. -/
structure ProfiledOutsideDyadicWitness (n : ℕ) (full : Bool)
    extends ProfiledDyadicWitness n full where
  excluded : ∀ H : FiniteGrp.{0}, Nonempty (model ≃* H) → ¬ Higman.HasCentralElementarySquares H

/-- Checked witnesses outside the central elementary square family add to its retained count. -/
theorem ProfiledOutsideDyadicWitness.add_le_gap {n m : ℕ} {full : Bool} (hn : 0 < n)
    (witnesses : Fin m → ProfiledOutsideDyadicWitness n full)
    (h : Function.Injective (fun i => (witnesses i).fingerprint)) :
    m + (classesWith (fun H => Higman.HasCentralElementarySquares H) (2 ^ n) \
        (doubleClass '' (cls '' {H : FiniteGrp.{0} | Nat.card H = 2 ^ (n - 1)}))).ncard ≤
      g (2 ^ n) - g (2 ^ (n - 1)) :=
  witnesses_add_class_two_retained_le_dyadic_gap hn (fun i => (witnesses i).model)
    (fun i => (witnesses i).card_model)
    (ProfiledDyadicWitness.distinct (fun i => (witnesses i).toProfiledDyadicWitness) h)
    (fun i => (witnesses i).undoubled) (fun i => (witnesses i).excluded)

end Erdos1160

/-- info: 'Erdos1160.ProfiledDyadicWitness.le_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.ProfiledDyadicWitness.le_gap
