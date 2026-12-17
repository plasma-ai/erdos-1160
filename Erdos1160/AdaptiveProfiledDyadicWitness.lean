module

public import Erdos1160.ProfiledDyadicWitness

@[expose] public section

namespace Erdos1160

/-- A reduced fingerprint and an optional refinement determined by its value.
The refinement is checked only in the selected reduced-fingerprint buckets. -/
structure AdaptiveProfileWitness (n : ℕ) (refine : ℕ → Bool) where
  reduced : ProfiledOutsideDyadicWitness n false
  fullFingerprint : ℕ
  fullFingerprint_eq : refine reduced.fingerprint = true →
    finiteGroupFingerprint true reduced.model = fullFingerprint

/-- An isomorphism preserves the reduced key and the refinement choice. -/
def AdaptiveProfileWitness.fingerprint {n : ℕ} {refine : ℕ → Bool}
    (w : AdaptiveProfileWitness n refine) : ℕ :=
  w.reduced.fingerprint * 2305843009213693951 +
    (if refine w.reduced.fingerprint then w.fullFingerprint else 0)

theorem AdaptiveProfileWitness.fingerprint_eq_of_mulEquiv {n : ℕ} {refine : ℕ → Bool}
    {w w' : AdaptiveProfileWitness n refine} (e : w.reduced.model ≃* w'.reduced.model) :
    w.fingerprint = w'.fingerprint := by
  have hred := w.reduced.fingerprint_eq.symm.trans
    ((finiteGroupFingerprint_eq_of_mulEquiv false e).trans w'.reduced.fingerprint_eq)
  unfold fingerprint
  rw [hred]
  by_cases hr : refine w'.reduced.fingerprint = true
  · have hfull := (w.fullFingerprint_eq (hred.symm ▸ hr)).symm.trans
      ((finiteGroupFingerprint_eq_of_mulEquiv true e).trans (w'.fullFingerprint_eq hr))
    simp only [ite_eq_left hr, hfull]
  · simp only [ite_eq_right hr]

/-- Adaptive profiles yield the same class-count certificate as full profiles. -/
theorem AdaptiveProfileWitness.add_le_gap {n m : ℕ} {refine : ℕ → Bool} (hn : 0 < n)
    (witnesses : Fin m → AdaptiveProfileWitness n refine)
    (h : Function.Injective (fun i => (witnesses i).fingerprint)) :
    m + (classesWith (fun H => Higman.HasCentralElementarySquares H) (2 ^ n) \
        (doubleClass '' (cls '' {H : FiniteGrp.{0} | Nat.card H = 2 ^ (n - 1)}))).ncard ≤
      g (2 ^ n) - g (2 ^ (n - 1)) :=
  witnesses_add_class_two_retained_le_dyadic_gap hn (fun i => (witnesses i).reduced.model)
    (fun i => (witnesses i).reduced.card_model)
    (fun _ _ e => h (AdaptiveProfileWitness.fingerprint_eq_of_mulEquiv e.some))
    (fun i => (witnesses i).reduced.undoubled) (fun i => (witnesses i).reduced.excluded)

end Erdos1160

/-- info: 'Erdos1160.AdaptiveProfileWitness.add_le_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.AdaptiveProfileWitness.add_le_gap
