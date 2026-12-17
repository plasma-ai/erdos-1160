module

public import Erdos1160.QuadraticSwapRank
public import Erdos1160.HigmanLinearAutOrder
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private abbrev V := Fin 4 → ZMod 2
private abbrev G := Multiplicative (AddAut V)
private abbrev std (i : Fin 4) : V := Pi.single i 1
private abbrev s₁ : AddAut V := binaryPermAut binarySwapOne
private abbrev s₂ : AddAut V := binaryPermAut binarySwapTwo

/-- The conjugation orbit of a binary coordinate permutation. -/
abbrev binaryPermOrbit (s : Equiv.Perm (Fin 4)) :=
  MulAction.orbit (ConjAct (Multiplicative (AddAut (Fin 4 → ZMod 2))))
    (Multiplicative.ofAdd (binaryPermAut s))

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

private theorem s₁_std_zero : s₁ (std 0) = std 1 := by decide +kernel
private theorem s₁_std_two : s₁ (std 2) = std 2 := by decide +kernel
private theorem s₁_std_three : s₁ (std 3) = std 3 := by decide +kernel
private theorem s₂_std_zero : s₂ (std 0) = std 1 := by decide +kernel
private theorem s₂_std_two : s₂ (std 2) = std 3 := by decide +kernel

private def oneCodeGood (w : V × V × V) : Bool :=
  let (a, b, c) := w
  decide (s₁ a ≠ a ∧ s₁ b = b ∧ s₁ c = c ∧ b ≠ 0 ∧ b ≠ a + s₁ a ∧
    c ≠ 0 ∧ c ≠ a + s₁ a ∧ c ≠ b ∧ c ≠ a + s₁ a + b)

private def twoCodeGood (w : V × V) : Bool :=
  let (a, b) := w
  decide (s₂ a ≠ a ∧ s₂ b ≠ b ∧ a + s₂ a ≠ b + s₂ b)

private theorem code_one (f : Stab s₁) :
    oneCodeGood (underlying f.val (std 0), underlying f.val (std 2),
      underlying f.val (std 3)) = true := by
  let A := underlying f.val
  have h0 : s₁ (A (std 0)) = A (std 1) := by
    simpa only [A, s₁_std_zero] using (stabilizer_commutes s₁ f (std 0)).symm
  have h2 : s₁ (A (std 2)) = A (std 2) := by
    simpa only [A, s₁_std_two] using (stabilizer_commutes s₁ f (std 2)).symm
  have h3 : s₁ (A (std 3)) = A (std 3) := by
    simpa only [A, s₁_std_three] using (stabilizer_commutes s₁ f (std 3)).symm
  apply decide_eq_true
  change s₁ (A (std 0)) ≠ A (std 0) ∧ s₁ (A (std 2)) = A (std 2) ∧
    s₁ (A (std 3)) = A (std 3) ∧ A (std 2) ≠ 0 ∧
    A (std 2) ≠ A (std 0) + s₁ (A (std 0)) ∧ A (std 3) ≠ 0 ∧
    A (std 3) ≠ A (std 0) + s₁ (A (std 0)) ∧ A (std 3) ≠ A (std 2) ∧
    A (std 3) ≠ A (std 0) + s₁ (A (std 0)) + A (std 2)
  refine ⟨?_, h2, h3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0]
    exact A.injective.ne (by decide +kernel)
  · intro h
    exact (by decide +kernel : std 2 ≠ 0) (A.injective (h.trans A.map_zero.symm))
  · rw [h0, ← A.map_add]
    exact A.injective.ne (by decide +kernel)
  · intro h
    exact (by decide +kernel : std 3 ≠ 0) (A.injective (h.trans A.map_zero.symm))
  · rw [h0, ← A.map_add]
    exact A.injective.ne (by decide +kernel)
  · exact A.injective.ne (by decide +kernel)
  · rw [h0, ← A.map_add, ← A.map_add]
    exact A.injective.ne (by decide +kernel)

private theorem code_two (f : Stab s₂) :
    twoCodeGood (underlying f.val (std 0), underlying f.val (std 2)) = true := by
  let A := underlying f.val
  have h0 : s₂ (A (std 0)) = A (std 1) := by
    simpa only [A, s₂_std_zero] using (stabilizer_commutes s₂ f (std 0)).symm
  have h2 : s₂ (A (std 2)) = A (std 3) := by
    simpa only [A, s₂_std_two] using (stabilizer_commutes s₂ f (std 2)).symm
  apply decide_eq_true
  change s₂ (A (std 0)) ≠ A (std 0) ∧ s₂ (A (std 2)) ≠ A (std 2) ∧
    A (std 0) + s₂ (A (std 0)) ≠ A (std 2) + s₂ (A (std 2))
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]
    exact A.injective.ne (by decide +kernel)
  · rw [h2]
    exact A.injective.ne (by decide +kernel)
  · rw [h0, h2, ← A.map_add, ← A.map_add]
    exact A.injective.ne (by decide +kernel)

private theorem forced_mate {s : AddAut V} (f g : Stab s) {i j : Fin 4}
    (hs : s (std i) = std j) (he : underlying f.val (std i) = underlying g.val (std i)) :
    underlying f.val (std j) = underlying g.val (std j) := by
  simpa only [hs] using (stabilizer_commutes s f (std i)).trans
    ((congrArg s he).trans (stabilizer_commutes s g (std i)).symm)

private theorem card_stab_one_le : Nat.card (Stab s₁) ≤ 192 := by
  let encode (f : Stab s₁) : {p : V × V × V // oneCodeGood p = true} :=
    ⟨(underlying f.val (std 0), underlying f.val (std 2),
      underlying f.val (std 3)), code_one f⟩
  have he : Function.Injective encode := by
    intro f g h
    have h0 := congrArg (fun p => p.val.1) h
    have h2 := congrArg (fun p => p.val.2.1) h
    have h3 := congrArg (fun p => p.val.2.2) h
    apply Subtype.ext
    apply ConjAct.ofConjAct.injective
    apply Multiplicative.toAdd.injective
    apply ext_std
    intro i
    fin_cases i
    · exact h0
    · change underlying f.val (std 1) = underlying g.val (std 1)
      exact forced_mate f g s₁_std_zero h0
    · exact h2
    · exact h3
  have hcard : Fintype.card {p : V × V × V // oneCodeGood p = true} = 192 := by
    decide +kernel
  exact (Nat.card_le_card_of_injective encode he).trans_eq
    ((Nat.card_eq_fintype_card).trans hcard)

private theorem card_stab_two_le : Nat.card (Stab s₂) ≤ 96 := by
  let encode (f : Stab s₂) : {p : V × V // twoCodeGood p = true} :=
    ⟨(underlying f.val (std 0), underlying f.val (std 2)), code_two f⟩
  have he : Function.Injective encode := by
    intro f g h
    have h0 := congrArg (fun p => p.val.1) h
    have h2 := congrArg (fun p => p.val.2) h
    apply Subtype.ext
    apply ConjAct.ofConjAct.injective
    apply Multiplicative.toAdd.injective
    apply ext_std
    intro i
    fin_cases i
    · exact h0
    · change underlying f.val (std 1) = underlying g.val (std 1)
      exact forced_mate f g s₂_std_zero h0
    · exact h2
    · change underlying f.val (std 3) = underlying g.val (std 3)
      exact forced_mate f g s₂_std_two h2
  have hcard : Fintype.card {p : V × V // twoCodeGood p = true} = 96 := by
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

/-- There are at least 105 binary automorphisms conjugate to the single swap. -/
theorem card_binarySwapOne_orbit_ge : 105 ≤ Nat.card (binaryPermOrbit binarySwapOne) := by
  have h := card_binaryPermOrbit_mul binarySwapOne
  have h' := Nat.mul_le_mul_left (Nat.card (binaryPermOrbit binarySwapOne)) card_stab_one_le
  rw [h] at h'
  omega

/-- There are at least 210 binary automorphisms conjugate to the double swap. -/
theorem card_binarySwapTwo_orbit_ge : 210 ≤ Nat.card (binaryPermOrbit binarySwapTwo) := by
  have h := card_binaryPermOrbit_mul binarySwapTwo
  have h' := Nat.mul_le_mul_left (Nat.card (binaryPermOrbit binarySwapTwo)) card_stab_two_le
  rw [h] at h'
  omega

end Erdos1160.Higman
