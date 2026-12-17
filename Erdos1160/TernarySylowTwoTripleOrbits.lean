module

public import Erdos1160.TernarySylowTwoMatrices
public import Mathlib.GroupTheory.GroupAction.ConjAct
import all Erdos1160.TernarySylowTwoMatrices
import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Conjugation orbits on triples in a ternary Sylow two subgroup

Each fixed triple consists of three elements of the same centralizer.
Burnside's lemma therefore evaluates the orbit count using only the
commutation table of the sixteen subgroup elements.
-/

@[expose] public section

open scoped BigOperators MatrixGroups

namespace Erdos1160

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private def commutingCode (p q : Code) : Prop := codeMul p q = codeMul q p

private instance (p q : Code) : Decidable (commutingCode p q) :=
  inferInstanceAs (Decidable (codeMul p q = codeMul q p))

private theorem codeEquiv_mul (p q : Code) :
    codeEquiv p * codeEquiv q = codeEquiv (codeMul p q) := by
  apply Subtype.ext
  exact codeUnit_mul p q

private theorem commutingCode_iff_smul (p q : Code) :
    commutingCode p q ↔ ConjAct.toConjAct (codeEquiv p) • codeEquiv q = codeEquiv q := by
  rw [commutingCode, ConjAct.toConjAct_smul, mul_inv_eq_iff_eq_mul,
    codeEquiv_mul, codeEquiv_mul, codeEquiv.injective.eq_iff]

private noncomputable def fixedTripleEquiv (p : Code) :
    (Fin 3 → {q : Code // commutingCode p q}) ≃
      MulAction.fixedBy (Fin 3 → ternaryTwoSubgroup) (ConjAct.toConjAct (codeEquiv p)) := by
  let e : {q : Code // commutingCode p q} ≃
      {x : ternaryTwoSubgroup // ConjAct.toConjAct (codeEquiv p) • x = x} :=
    codeEquiv.subtypeEquiv (commutingCode_iff_smul p)
  refine (Equiv.piCongrRight fun _ : Fin 3 => e).trans
    (Equiv.subtypePiEquivPi.symm.trans ((Equiv.refl _).subtypeEquiv fun v => ?_))
  change (∀ i : Fin 3, ConjAct.toConjAct (codeEquiv p) • v i = v i) ↔
    v ∈ MulAction.fixedBy (Fin 3 → ternaryTwoSubgroup) (ConjAct.toConjAct (codeEquiv p))
  rw [MulAction.mem_fixedBy]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

private def codeFixedCount (p : Code) : ℕ := Fintype.card {q : Code // commutingCode p q} ^ 3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sum_codeFixedCount : (∑ p : Code, codeFixedCount p) = 11776 := by
  decide +kernel

private theorem card_ternaryTwoTripleOrbits :
    Nat.card (MulAction.orbitRel.Quotient (ConjAct ternaryTwoSubgroup)
      (Fin 3 → ternaryTwoSubgroup)) = 736 := by
  let S := ternaryTwoSubgroup
  let X := Fin 3 → S
  let Ω := MulAction.orbitRel.Quotient (ConjAct S) X
  let : Fintype S := Fintype.ofEquiv Code codeEquiv
  let : Fintype Ω := Fintype.ofFinite _
  let (u : ConjAct S) : Fintype (MulAction.fixedBy X u) := Fintype.ofFinite _
  let e : Code ≃ ConjAct S := codeEquiv.trans ConjAct.toConjAct.toEquiv
  have hfixed (p : Code) : Fintype.card (MulAction.fixedBy X (e p)) = codeFixedCount p := by
    calc
      _ = Nat.card (Fin 3 → {q : Code // commutingCode p q}) := by
        rw [← Nat.card_eq_fintype_card]
        exact Nat.card_congr (fixedTripleEquiv p).symm
      _ = _ := by rw [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card]; rfl
  have hsum := Fintype.sum_equiv e codeFixedCount
    (fun u => Fintype.card (MulAction.fixedBy X u)) (fun p => (hfixed p).symm)
  have hburnside := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group (G := ConjAct S) (X := X)
  have hGroup : Fintype.card (ConjAct S) = 16 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr ConjAct.ofConjAct.toEquiv]
    exact card_ternaryTwoSubgroup
  have hcount : 11776 = Nat.card Ω * 16 := calc
    _ = ∑ p : Code, codeFixedCount p := sum_codeFixedCount.symm
    _ = ∑ u : ConjAct S, Fintype.card (MulAction.fixedBy X u) := hsum
    _ = Fintype.card Ω * Fintype.card (ConjAct S) := hburnside
    _ = _ := by rw [hGroup, Nat.card_eq_fintype_card]
  change Nat.card Ω = 736
  omega

/-- A Sylow two subgroup of the ternary general linear group in dimension two
has sixteen elements, six square roots of the identity, and 736 simultaneous
conjugation orbits on ordered triples. -/
theorem exists_sylow_two_ternary_two_triple_orbits : ∃ P : Sylow 2 (GL (Fin 2) (ZMod 3)),
    Nat.card P = 16 ∧ Nat.card {p : P // p ^ 2 = 1} = 6 ∧
    Nat.card (MulAction.orbitRel.Quotient (ConjAct P) (Fin 3 → P)) = 736 := by
  have hp : IsPGroup 2 ternaryTwoSubgroup := IsPGroup.of_card (n := 4) card_ternaryTwoSubgroup
  have hL : Nat.card (GL (Fin 2) (ZMod 3)) = 48 :=
    (Matrix.card_GL_field (𝔽 := ZMod 3) 2).trans (by decide +kernel)
  have hindex : ternaryTwoSubgroup.index = 3 := by
    have h := ternaryTwoSubgroup.card_mul_index
    rw [card_ternaryTwoSubgroup, hL] at h
    omega
  exact ⟨hp.toSylow (by rw [hindex]; decide), card_ternaryTwoSubgroup,
    card_ternaryTwoSquares, card_ternaryTwoTripleOrbits⟩

end Erdos1160

/-- info: 'Erdos1160.exists_sylow_two_ternary_two_triple_orbits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_sylow_two_ternary_two_triple_orbits
