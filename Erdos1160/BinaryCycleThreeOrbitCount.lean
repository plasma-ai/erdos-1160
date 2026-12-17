module

public import Erdos1160.BinarySwapOrbitCounts
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Cycle the first three coordinates and fix the fourth. -/
def binaryCycleThreeFour : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2

private abbrev V := Fin 4 → ZMod 2
private abbrev G := Multiplicative (AddAut V)
private abbrev std (i : Fin 4) : V := Pi.single i 1
private abbrev s : AddAut V := binaryPermAut binaryCycleThreeFour

private abbrev Stab (s : AddAut V) :=
  MulAction.stabilizer (ConjAct G) (Multiplicative.ofAdd s)

private abbrev underlying (f : ConjAct G) : AddAut V :=
  Multiplicative.toAdd (ConjAct.ofConjAct f)

private theorem stabilizer_commutes (s : AddAut V) (f : Stab s) (x : V) :
    underlying f.val (s x) = s (underlying f.val x) := by
  have h := MulAction.mem_stabilizer_iff.mp f.property
  rw [ConjAct.smul_def, mul_inv_eq_iff_eq_mul] at h
  exact congrArg (fun F : G => Multiplicative.toAdd F x) h

private theorem ext_std {f g : AddAut V} (h : ∀ i : Fin 4, f (std i) = g (std i)) : f = g := by
  let f' := f.toAddMonoidHom.toZModLinearMap 2
  let g' := g.toAddMonoidHom.toZModLinearMap 2
  have he : f' = g' := by
    apply (Pi.basisFun (ZMod 2) (Fin 4)).ext
    intro i
    rw [Pi.basisFun_apply]
    change f (std i) = g (std i)
    exact h i
  apply AddEquiv.ext
  intro x
  change f' x = g' x
  exact DFunLike.congr_fun he x

private theorem s_std_zero : s (std 0) = std 2 := by decide +kernel
private theorem s_std_two : s (std 2) = std 1 := by decide +kernel
private theorem s_std_three : s (std 3) = std 3 := by decide +kernel

/-- The coordinate change induced by the cycle has order dividing three. -/
theorem binaryPermAut_cycleThreeFour_pow_three :
    Multiplicative.ofAdd (binaryPermAut binaryCycleThreeFour) ^ 3 = 1 := by
  rw [pow_succ, pow_two]
  change s + s + s = 0
  apply AddEquiv.ext
  intro x
  funext i
  have h : ∀ j, binaryCycleThreeFour (binaryCycleThreeFour (binaryCycleThreeFour j)) = j := by
    decide +kernel
  change x (binaryCycleThreeFour (binaryCycleThreeFour (binaryCycleThreeFour i))) = x i
  rw [h]

/-- The coordinate change induced by the cycle is nonidentity. -/
theorem binaryPermAut_cycleThreeFour_ne_one :
    Multiplicative.ofAdd (binaryPermAut binaryCycleThreeFour) ≠ 1 := by
  intro h
  have he := congrArg (fun f : G => Multiplicative.toAdd f (std 0)) h
  change s (std 0) = std 0 at he
  rw [s_std_zero] at he
  exact (by decide +kernel : std 2 ≠ std 0) he

private def codeGood (w : V × V) : Bool :=
  let (a, b) := w
  decide (s a ≠ a ∧ a + s a + s (s a) ≠ 0 ∧ s b = b ∧ b ≠ 0 ∧
    b ≠ a + s a + s (s a))

private theorem code_of_stabilizer (f : Stab s) :
    codeGood (underlying f.val (std 0), underlying f.val (std 3)) = true := by
  let A := underlying f.val
  have h0 : s (A (std 0)) = A (std 2) := by
    simpa only [A, s_std_zero] using (stabilizer_commutes s f (std 0)).symm
  have h2 : s (A (std 2)) = A (std 1) := by
    simpa only [A, s_std_two] using (stabilizer_commutes s f (std 2)).symm
  have h3 : s (A (std 3)) = A (std 3) := by
    simpa only [A, s_std_three] using (stabilizer_commutes s f (std 3)).symm
  apply decide_eq_true
  change s (A (std 0)) ≠ A (std 0) ∧
    A (std 0) + s (A (std 0)) + s (s (A (std 0))) ≠ 0 ∧
    s (A (std 3)) = A (std 3) ∧ A (std 3) ≠ 0 ∧
    A (std 3) ≠ A (std 0) + s (A (std 0)) + s (s (A (std 0)))
  rw [h0, h2, ← A.map_add, ← A.map_add]
  refine ⟨A.injective.ne (by decide +kernel), ?_, h3, ?_, A.injective.ne (by decide +kernel)⟩
  · intro h
    exact (by decide +kernel : std 0 + std 2 + std 1 ≠ 0)
      (A.injective (h.trans A.map_zero.symm))
  · intro h
    exact (by decide +kernel : std 3 ≠ 0) (A.injective (h.trans A.map_zero.symm))

private theorem forced_mate {s : AddAut V} (f g : Stab s) {i j : Fin 4}
    (hs : s (std i) = std j) (he : underlying f.val (std i) = underlying g.val (std i)) :
    underlying f.val (std j) = underlying g.val (std j) := by
  simpa only [hs] using (stabilizer_commutes s f (std i)).trans
    ((congrArg s he).trans (stabilizer_commutes s g (std i)).symm)

private theorem card_stab_le : Nat.card (Stab s) ≤ 18 := by
  let encode (f : Stab s) : {p : V × V // codeGood p = true} :=
    ⟨(underlying f.val (std 0), underlying f.val (std 3)), code_of_stabilizer f⟩
  have he : Function.Injective encode := by
    intro f g h
    have h0 := congrArg (fun p => p.val.1) h
    have h3 := congrArg (fun p => p.val.2) h
    have h2 := forced_mate f g s_std_zero h0
    have h1 := forced_mate f g s_std_two h2
    apply Subtype.ext
    apply ConjAct.ofConjAct.injective
    apply Multiplicative.toAdd.injective
    apply ext_std
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hcard : Fintype.card {p : V × V // codeGood p = true} = 18 := by
    decide +kernel
  exact (Nat.card_le_card_of_injective encode he).trans_eq
    ((Nat.card_eq_fintype_card).trans hcard)

private theorem card_binaryPermOrbit_mul (s : Equiv.Perm (Fin 4)) :
    Nat.card (binaryPermOrbit s) * Nat.card (Stab (binaryPermAut s)) = 20160 := by
  rw [← Nat.card_prod, Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup
    (ConjAct G) (Multiplicative.ofAdd (binaryPermAut s)))]
  have h := Nat.card_congr (ConjAct.ofConjAct (G := G)).toEquiv
  rw [h, Nat.card_congr Multiplicative.toAdd, card_addAut_eq_glCard]
  decide +kernel

/-- At least 1120 binary automorphisms are conjugate to the coordinate cycle. -/
theorem card_binaryCycleThreeFour_orbit_ge :
    1120 ≤ Nat.card (binaryPermOrbit binaryCycleThreeFour) := by
  have h := card_binaryPermOrbit_mul binaryCycleThreeFour
  have h' := Nat.mul_le_mul_left (Nat.card (binaryPermOrbit binaryCycleThreeFour)) card_stab_le
  rw [h] at h'
  omega

/-- The conjugates of the coordinate cycle contribute at least 1120 changes. -/
theorem card_conjugateTo_binaryCycleThreeFour_ge :
    1120 ≤ Nat.card {A : AddAut (Fin 4 → ZMod 2) //
      IsConj (Multiplicative.ofAdd A) (Multiplicative.ofAdd (binaryPermAut binaryCycleThreeFour))} := by
  let f : AddAut V ≃ Multiplicative (AddAut V) :=
    ⟨Multiplicative.ofAdd, Multiplicative.toAdd, fun _ => rfl, fun _ => rfl⟩
  rw [Nat.card_congr (f.subtypeEquiv fun _ => (ConjAct.mem_orbit_conjAct).symm)]
  exact card_binaryCycleThreeFour_orbit_ge

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_conjugateTo_binaryCycleThreeFour_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_conjugateTo_binaryCycleThreeFour_ge
