module

public import Erdos1160.HigmanJacobiExteriorColumn
public import Erdos1160.HigmanThirdLayerTwoScalarCount

import Mathlib.Tactic.FinCases

/-!
# Central third-layer charts with two Jacobi constraints
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Interpret the entries of a scalar action array as row functionals. -/
noncomputable def scalarArrayPairing {d k : ℕ} (A : Fin d → Fin k → ZMod 2) (i : Fin d) :
    (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  (Pi.basisFun (ZMod 2) (Fin k)).constr (ZMod 2) (A i)

@[simp] theorem scalarArrayPairing_apply_single {d k : ℕ} (A : Fin d → Fin k → ZMod 2)
    (i : Fin d) (j : Fin k) : scalarArrayPairing A i (Pi.single j 1) = A i j := by
  rw [← Pi.basisFun_apply]
  exact (Pi.basisFun (ZMod 2) (Fin k)).constr_basis (ZMod 2) (A i) j

/-- The first scalar action is diagonal and the quotient coefficients satisfy
Jacobi for both scalar actions. -/
def JointTwoScalarRelators {d k r : ℕ} (hk : r ≤ k) (P : (Fin d → Fin k → ZMod 2) → Prop)
    (c : CentralThirdLayerRelatorData d k 2) : Prop :=
  DiagonalTwoScalarRelators hk c ∧ P (fun i j => c.action i j 1) ∧
    jacobiCoefficientMap (scalarArrayPairing (fun i j => c.action i j 1)) (fun p => (c.coeff p).1) = 0

/-- Groups admitting a two-scalar chart with the specified second action. -/
def HasJointTwoScalarChart {k r : ℕ} (d : ℕ) (hk : r ≤ k) (P : (Fin d → Fin k → ZMod 2) → Prop)
    (G : FiniteGrp.{0}) : Prop :=
  ∃ c : CentralThirdLayerRelatorData d k 2, JointTwoScalarRelators hk P c ∧
    Nonempty (CentralThirdLayerChart c G)

private abbrev JointTwoScalarFiber {d k r : ℕ} (hk : r ≤ k) (A : Fin d → Fin k → ZMod 2) :=
  ((jacobiCoefficientMap (scalarArrayPairing A)).domRestrict
    (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker).ker ×
    (Idx d → Fin 2 → ZMod 2) × (Fin k → Fin 2 → ZMod 2)

private abbrev JointTwoScalarCode {d k r : ℕ} (hk : r ≤ k)
    (P : (Fin d → Fin k → ZMod 2) → Prop) :=
  (A : {A // P A}) × JointTwoScalarFiber hk A.val

private theorem card_jointTwoScalarFiber_le {d k r s : ℕ} (hd : r ≤ d) (hk : r ≤ k)
    (A : Fin d → Fin k → ZMod 2)
    (hs : s ≤ Module.finrank (ZMod 2) ((jacobiCoefficientMap (scalarArrayPairing A)).domRestrict
      (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker).range) :
    Nat.card (JointTwoScalarFiber hk A) ≤
      2 ^ (k * (d * (d + 1) / 2) - (d.choose 3 - (d - r).choose 3) - s +
        2 * (d * (d + 1) / 2) + 2 * k) := by
  let D := d * (d + 1) / 2
  let S := d.choose 3 - (d - r).choose 3
  let E := k * D - S - s
  let F := ((jacobiCoefficientMap (scalarArrayPairing A)).domRestrict
    (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker).ker
  have hker : Nat.card F ≤ 2 ^ E := card_ker_restrictedJacobi_le hd hk (scalarArrayPairing A) hs
  calc
    _ = Nat.card F * ((2 ^ 2) ^ D * (2 ^ 2) ^ k) := by
      simp only [JointTwoScalarFiber, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
        Nat.card_eq_fintype_card (α := Idx d), card_idx, F, D]
    _ ≤ 2 ^ E * ((2 ^ 2) ^ D * (2 ^ 2) ^ k) := Nat.mul_le_mul_right _ hker
    _ = _ := by
      simp only [← pow_mul, ← pow_add, E, D, S, Nat.add_assoc]

/-- A count of second actions and a uniform rank lower bound for the second
Jacobi map give the total chart count. -/
theorem gWith_jointTwoScalarChart_le {d k r a s : ℕ} (hd : r ≤ d) (hk : r ≤ k)
    (P : (Fin d → Fin k → ZMod 2) → Prop) (hA : Nat.card {A // P A} ≤ 2 ^ a)
    (hs : ∀ A, P A → s ≤ Module.finrank (ZMod 2) ((jacobiCoefficientMap (scalarArrayPairing A)).domRestrict
      (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker).range) :
    gWith (HasJointTwoScalarChart d hk P) (2 ^ ((2 + k) + d)) ≤
      2 ^ (k * (d * (d + 1) / 2) - (d.choose 3 - (d - r).choose 3) - s +
        2 * (d * (d + 1) / 2) + 2 * k + a) := by
  classical
  let X := {c : CentralThirdLayerRelatorData d k 2 // JointTwoScalarRelators hk P c}
  let code (c : X) : JointTwoScalarCode hk P :=
    ⟨⟨fun i j => c.val.action i j 1, c.property.2.1⟩,
      ⟨⟨fun p => (c.val.coeff p).1, c.property.1.2⟩, LinearMap.mem_ker.mpr c.property.2.2⟩,
      (fun p => (c.val.coeff p).2), c.val.lowerSquare⟩
  have hinj : Function.Injective code := by
    intro c c' h
    apply Subtype.ext
    have hfst := congrArg (fun q : JointTwoScalarCode hk P => q.2.1.val.val) h
    have hsnd := congrArg (fun q : JointTwoScalarCode hk P => q.2.2.1) h
    have hlow := congrArg (fun q : JointTwoScalarCode hk P => q.2.2.2) h
    have hfree := congrArg (fun q : JointTwoScalarCode hk P => q.1.val) h
    have hc : c.val.coeff = c'.val.coeff :=
      funext fun p => Prod.ext (congrFun hfst p) (congrFun hsnd p)
    have ha : c.val.action = c'.val.action := by
      funext i j l
      fin_cases l
      · exact (c.property.1.1 i j).trans (c'.property.1.1 i j).symm
      · exact congrFun (congrFun hfree i) j
    cases c with
    | mk c hc' =>
      cases c' with
      | mk c' hc'' =>
        cases c
        cases c'
        simp only at hc hlow ha
        cases hc
        cases hlow
        cases ha
        rfl
  let D := d * (d + 1) / 2
  let E := k * D - (d.choose 3 - (d - r).choose 3) - s + 2 * D + 2 * k
  let : Fintype {A // P A} := Fintype.ofFinite _
  have hcount (A : {A // P A}) : Nat.card (JointTwoScalarFiber hk A.val) ≤ 2 ^ E :=
    card_jointTwoScalarFiber_le hd hk A.val (hs A.val A.property)
  calc
    _ ≤ Nat.card X := gWith_centralThirdLayerChart_le (JointTwoScalarRelators hk P)
    _ ≤ Nat.card (JointTwoScalarCode hk P) := Nat.card_le_card_of_injective code hinj
    _ = ∑ A : {A // P A}, Nat.card (JointTwoScalarFiber hk A.val) := Nat.card_sigma
    _ ≤ ∑ _A : {A // P A}, 2 ^ E := Finset.sum_le_sum fun A _ => hcount A
    _ = Nat.card {A // P A} * 2 ^ E := by simp [Nat.card_eq_fintype_card]
    _ ≤ 2 ^ a * 2 ^ E := Nat.mul_le_mul_right _ hA
    _ = _ := by rw [← pow_add, Nat.add_comm a]

/-- If every allowed second action has a nonzero entry outside the first
(r) columns, the chart count includes the exterior-column Jacobi saving. -/
theorem gWith_jointTwoScalarChart_exterior_le {d k r a : ℕ} (hd : r ≤ d) (hk : r ≤ k)
    (P : (Fin d → Fin k → ZMod 2) → Prop) (hA : Nat.card {A // P A} ≤ 2 ^ a)
    (hcolumn : ∀ A, P A → ∃ (i : Fin d) (j : Fin k), r ≤ j.val ∧ A i j = 1) :
    gWith (HasJointTwoScalarChart d hk P) (2 ^ ((2 + k) + d)) ≤
      2 ^ (k * (d * (d + 1) / 2) - (d.choose 3 - (d - r).choose 3) - (d - 1).choose 2 +
        2 * (d * (d + 1) / 2) + 2 * k + a) := by
  apply gWith_jointTwoScalarChart_le hd hk P hA
  intro A hP
  obtain ⟨i, j, hj, hij⟩ := hcolumn A hP
  exact choose_sub_one_two_le_finrank_range_restrictedJacobi_of_exterior hk
    (scalarArrayPairing A) i j hj (by simpa using hij)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_jointTwoScalarChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_jointTwoScalarChart_le

/-- info: 'Erdos1160.Higman.gWith_jointTwoScalarChart_exterior_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_jointTwoScalarChart_exterior_le
