module

public import Erdos1160.HigmanJointTwoScalarCount
public import Erdos1160.HigmanThirdLayerFirstScalarCount

import Mathlib.Tactic.FinCases

/-!
# Central third-layer charts with three Jacobi constraints
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- The Jacobi map of a scalar action on the kernel of the diagonal Jacobi map. -/
noncomputable abbrev restrictedScalarJacobi {d k r : ℕ} (hk : r ≤ k)
    (A : Fin d → Fin k → ZMod 2) :=
  (jacobiCoefficientMap (scalarArrayPairing A)).domRestrict
    (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker

/-- A diagonal first action, two specified additional actions, and all three Jacobi equations. -/
def JointThreeScalarRelators {d k r : ℕ} (hk : r ≤ k)
    (P : (Fin d → Fin k → ZMod 2) → (Fin d → Fin k → ZMod 2) → Prop)
    (c : CentralThirdLayerRelatorData d k 3) : Prop :=
  DiagonalThreeScalarRelators hk c ∧ P (fun i j => c.action i j 1) (fun i j => c.action i j 2) ∧
    jacobiCoefficientMap (scalarArrayPairing (fun i j => c.action i j 1)) (fun p => (c.coeff p).1) = 0 ∧
    jacobiCoefficientMap (scalarArrayPairing (fun i j => c.action i j 2)) (fun p => (c.coeff p).1) = 0

/-- Groups admitting a joint three-scalar chart with the specified actions. -/
def HasJointThreeScalarChart {k r : ℕ} (d : ℕ) (hk : r ≤ k)
    (P : (Fin d → Fin k → ZMod 2) → (Fin d → Fin k → ZMod 2) → Prop) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : CentralThirdLayerRelatorData d k 3, JointThreeScalarRelators hk P c ∧
    Nonempty (CentralThirdLayerChart c G)

private noncomputable abbrev JointThreeScalarFiber {d k r : ℕ} (hk : r ≤ k)
    (A B : Fin d → Fin k → ZMod 2) :=
  ↥((restrictedScalarJacobi hk A).ker ⊓ (restrictedScalarJacobi hk B).ker) ×
    (Idx d → Fin 3 → ZMod 2) × (Fin k → Fin 3 → ZMod 2)

private noncomputable abbrev JointThreeScalarCode {d k r : ℕ} (hk : r ≤ k)
    (P : (Fin d → Fin k → ZMod 2) → (Fin d → Fin k → ZMod 2) → Prop) :=
  (A : {A : (Fin d → Fin k → ZMod 2) × (Fin d → Fin k → ZMod 2) // P A.1 A.2}) ×
    JointThreeScalarFiber hk A.val.1 A.val.2

private theorem card_jointThreeScalarFiber_le {d k r s : ℕ} (hd : r ≤ d) (hk : r ≤ k)
    (A B : Fin d → Fin k → ZMod 2)
    (hs : s ≤ Module.finrank (ZMod 2) (restrictedScalarJacobi hk A).range ∨
      s ≤ Module.finrank (ZMod 2) (restrictedScalarJacobi hk B).range) :
    Nat.card (JointThreeScalarFiber hk A B) ≤
      2 ^ (k * (d * (d + 1) / 2) - (d.choose 3 - (d - r).choose 3) - s +
        3 * (d * (d + 1) / 2) + 3 * k) := by
  let D := d * (d + 1) / 2
  let S := d.choose 3 - (d - r).choose 3
  let E := k * D - S - s
  let F := (restrictedScalarJacobi hk A).ker ⊓ (restrictedScalarJacobi hk B).ker
  have hker : Nat.card F ≤ 2 ^ E := by
    rcases hs with hA | hB
    · exact (Nat.card_le_card_of_injective (Submodule.inclusion (inf_le_left : F ≤ _))
        (Submodule.inclusion_injective _)).trans (card_ker_restrictedJacobi_le hd hk _ hA)
    · exact (Nat.card_le_card_of_injective (Submodule.inclusion (inf_le_right : F ≤ _))
        (Submodule.inclusion_injective _)).trans (card_ker_restrictedJacobi_le hd hk _ hB)
  calc
    _ = Nat.card F * ((2 ^ 3) ^ D * (2 ^ 3) ^ k) := by
      simp only [JointThreeScalarFiber, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
        Nat.card_eq_fintype_card (α := Idx d), card_idx, F, D]
    _ ≤ 2 ^ E * ((2 ^ 3) ^ D * (2 ^ 3) ^ k) := Nat.mul_le_mul_right _ hker
    _ = _ := by simp only [← pow_mul, ← pow_add, E, D, S, Nat.add_assoc]

/-- Count joint three-scalar charts using the number of action pairs and a lower
bound on either of their Jacobi ranks after imposing the first Jacobi equation. -/
theorem gWith_jointThreeScalarChart_le {d k r a s : ℕ} (hd : r ≤ d) (hk : r ≤ k)
    (P : (Fin d → Fin k → ZMod 2) → (Fin d → Fin k → ZMod 2) → Prop)
    (hA : Nat.card {A : (Fin d → Fin k → ZMod 2) × (Fin d → Fin k → ZMod 2) // P A.1 A.2} ≤ 2 ^ a)
    (hs : ∀ A B, P A B →
      s ≤ Module.finrank (ZMod 2) (restrictedScalarJacobi hk A).range ∨
      s ≤ Module.finrank (ZMod 2) (restrictedScalarJacobi hk B).range) :
    gWith (HasJointThreeScalarChart d hk P) (2 ^ ((3 + k) + d)) ≤
      2 ^ (k * (d * (d + 1) / 2) - (d.choose 3 - (d - r).choose 3) - s +
        3 * (d * (d + 1) / 2) + 3 * k + a) := by
  classical
  let X := {c : CentralThirdLayerRelatorData d k 3 // JointThreeScalarRelators hk P c}
  let code (c : X) : JointThreeScalarCode hk P :=
    ⟨⟨(fun i j => c.val.action i j 1, fun i j => c.val.action i j 2), c.property.2.1⟩,
      ⟨⟨fun p => (c.val.coeff p).1, c.property.1.2⟩,
        Submodule.mem_inf.mpr ⟨LinearMap.mem_ker.mpr c.property.2.2.1,
          LinearMap.mem_ker.mpr c.property.2.2.2⟩⟩, (fun p => (c.val.coeff p).2), c.val.lowerSquare⟩
  have hinj : Function.Injective code := by
    intro c c' h
    apply Subtype.ext
    have hfst := congrArg (fun q : JointThreeScalarCode hk P => q.2.1.val.val) h
    have hsnd := congrArg (fun q : JointThreeScalarCode hk P => q.2.2.1) h
    have hlow := congrArg (fun q : JointThreeScalarCode hk P => q.2.2.2) h
    have hfirst := congrArg (fun q : JointThreeScalarCode hk P => q.1.val.1) h
    have hsecond := congrArg (fun q : JointThreeScalarCode hk P => q.1.val.2) h
    have hc : c.val.coeff = c'.val.coeff :=
      funext fun p => Prod.ext (congrFun hfst p) (congrFun hsnd p)
    have ha : c.val.action = c'.val.action := by
      funext i j l
      fin_cases l
      · exact (c.property.1.1 i j).trans (c'.property.1.1 i j).symm
      · exact congrFun (congrFun hfirst i) j
      · exact congrFun (congrFun hsecond i) j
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
  let E := k * D - (d.choose 3 - (d - r).choose 3) - s + 3 * D + 3 * k
  let A := {A : (Fin d → Fin k → ZMod 2) × (Fin d → Fin k → ZMod 2) // P A.1 A.2}
  let : Fintype A := Fintype.ofFinite _
  have hcount (q : A) : Nat.card (JointThreeScalarFiber hk q.val.1 q.val.2) ≤ 2 ^ E :=
    card_jointThreeScalarFiber_le hd hk q.val.1 q.val.2 (hs q.val.1 q.val.2 q.property)
  calc
    _ ≤ Nat.card X := gWith_centralThirdLayerChart_le (JointThreeScalarRelators hk P)
    _ ≤ Nat.card (JointThreeScalarCode hk P) := Nat.card_le_card_of_injective code hinj
    _ = ∑ q : A, Nat.card (JointThreeScalarFiber hk q.val.1 q.val.2) := Nat.card_sigma
    _ ≤ ∑ _q : A, 2 ^ E := Finset.sum_le_sum fun q _ => hcount q
    _ = Nat.card A * 2 ^ E := by simp [Nat.card_eq_fintype_card]
    _ ≤ 2 ^ a * 2 ^ E := Nat.mul_le_mul_right _ hA
    _ = _ := by rw [← pow_add, Nat.add_comm a]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_jointThreeScalarChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_jointThreeScalarChart_le
