module

public import Erdos1160.HigmanJointThreeScalarCount

/-!
# Joint scalar charts for a central elementary third layer
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- The first action is diagonal and all scalar actions satisfy Jacobi. -/
def JointScalarRelators {d k r t : ℕ} (hk : r ≤ k) (P : (Fin t → Fin d → Fin k → ZMod 2) → Prop)
    (c : CentralThirdLayerRelatorData d k (t + 1)) : Prop :=
  DiagonalFirstScalarRelators hk c ∧ P (fun l i j => c.action i j l.succ) ∧
    ∀ l : Fin t,
      jacobiCoefficientMap (scalarArrayPairing (fun i j => c.action i j l.succ))
        (fun p => (c.coeff p).1) = 0

/-- Groups admitting a joint chart with the prescribed actions. -/
def HasJointScalarChart {k r t : ℕ} (d : ℕ) (hk : r ≤ k)
    (P : (Fin t → Fin d → Fin k → ZMod 2) → Prop) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : CentralThirdLayerRelatorData d k (t + 1),
    JointScalarRelators hk P c ∧ Nonempty (CentralThirdLayerChart c G)

private noncomputable abbrev JointScalarKernel {d k r t : ℕ} (hk : r ≤ k)
    (A : Fin t → Fin d → Fin k → ZMod 2) :=
  ⨅ l : Fin t, (restrictedScalarJacobi hk (A l)).ker

private noncomputable abbrev JointScalarFiber {d k r t : ℕ} (hk : r ≤ k)
    (A : Fin t → Fin d → Fin k → ZMod 2) :=
  ↥(JointScalarKernel hk A) × (Idx d → Fin (t + 1) → ZMod 2) × (Fin k → Fin (t + 1) → ZMod 2)

private noncomputable abbrev JointScalarCode {d k r t : ℕ} (hk : r ≤ k)
    (P : (Fin t → Fin d → Fin k → ZMod 2) → Prop) :=
  (A : {A // P A}) × JointScalarFiber hk A.val

private theorem jointScalar_savings_le {d k r t s : ℕ} (hd : r ≤ d) (hk : r ≤ k)
    (A : Fin t → Fin d → Fin k → ZMod 2) (l : Fin t)
    (hs : s ≤ Module.finrank (ZMod 2) (restrictedScalarJacobi hk (A l)).range) :
    d.choose 3 - (d - r).choose 3 + s ≤ k * (d * (d + 1) / 2) := by
  have hfirst := finrank_ker_diagonalJacobi_add_choose hd hk
  have hsecond := (restrictedScalarJacobi hk (A l)).finrank_range_add_finrank_ker
  change _ + _ = Module.finrank (ZMod 2)
    (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker at hsecond
  omega

private theorem card_jointScalarFiber_le {d k r t s : ℕ} (hd : r ≤ d) (hk : r ≤ k)
    (A : Fin t → Fin d → Fin k → ZMod 2) (l : Fin t)
    (hs : s ≤ Module.finrank (ZMod 2) (restrictedScalarJacobi hk (A l)).range) :
    Nat.card (JointScalarFiber hk A) ≤
      2 ^ (k * (d * (d + 1) / 2) - (d.choose 3 - (d - r).choose 3) - s +
        (t + 1) * (d * (d + 1) / 2) + (t + 1) * k) := by
  let D := d * (d + 1) / 2
  let E := k * D - (d.choose 3 - (d - r).choose 3) - s
  have hsub : JointScalarKernel hk A ≤ (restrictedScalarJacobi hk (A l)).ker := iInf_le _ l
  have hker : Nat.card (JointScalarKernel hk A) ≤ 2 ^ E :=
    (Nat.card_le_card_of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)).trans
      (card_ker_restrictedJacobi_le hd hk (scalarArrayPairing (A l)) hs)
  calc
    _ = Nat.card (JointScalarKernel hk A) * ((2 ^ (t + 1)) ^ D * (2 ^ (t + 1)) ^ k) := by
      simp only [JointScalarFiber, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
        Nat.card_eq_fintype_card (α := Idx d), card_idx, D]
    _ ≤ 2 ^ E * ((2 ^ (t + 1)) ^ D * (2 ^ (t + 1)) ^ k) := Nat.mul_le_mul_right _ hker
    _ = _ := by simp only [← pow_mul, ← pow_add, E, D, Nat.add_assoc]

/-- The action table count and the rank of one restricted Jacobi map bound the chart count. -/
theorem gWith_jointScalarChart_le {d k r t a s : ℕ} (hd : r ≤ d) (hk : r ≤ k)
    (P : (Fin t → Fin d → Fin k → ZMod 2) → Prop) (hcount : Nat.card {A // P A} ≤ 2 ^ a)
    (hs : ∀ A, P A → ∃ l : Fin t, s ≤ Module.finrank (ZMod 2) (restrictedScalarJacobi hk (A l)).range) :
    gWith (HasJointScalarChart d hk P) (2 ^ (((t + 1) + k) + d)) ≤
      2 ^ ((k + (t + 1)) * (d * (d + 1) / 2) + (t + 1) * k + a - (d.choose 3 - (d - r).choose 3) - s) := by
  classical
  let X := {c : CentralThirdLayerRelatorData d k (t + 1) // JointScalarRelators hk P c}
  let encode (c : X) : JointScalarCode hk P :=
    ⟨⟨fun l i j => c.val.action i j l.succ, c.property.2.1⟩,
      ⟨⟨fun p => (c.val.coeff p).1, c.property.1.2⟩,
        (Submodule.mem_iInf _).mpr fun l => LinearMap.mem_ker.mpr (c.property.2.2 l)⟩,
      (fun p => (c.val.coeff p).2), c.val.lowerSquare⟩
  have hinj : Function.Injective encode := by
    intro c c' h
    apply Subtype.ext
    have hfst := congrArg (fun q : JointScalarCode hk P => q.2.1.val.val) h
    have hsnd := congrArg (fun q : JointScalarCode hk P => q.2.2.1) h
    have hlow := congrArg (fun q : JointScalarCode hk P => q.2.2.2) h
    have hfree := congrArg (fun q : JointScalarCode hk P => q.1.val) h
    have hc : c.val.coeff = c'.val.coeff :=
      funext fun p => Prod.ext (congrFun hfst p) (congrFun hsnd p)
    have ha : c.val.action = c'.val.action := by
      funext i j l
      refine Fin.cases ?_ (fun a => ?_) l
      · exact (c.property.1.1 i j).trans (c'.property.1.1 i j).symm
      · exact congrArg (fun A : Fin t → Fin d → Fin k → ZMod 2 => A a i j) hfree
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
  let E := k * D - (d.choose 3 - (d - r).choose 3) - s + (t + 1) * D + (t + 1) * k
  let Z := {A // P A}
  let : Fintype Z := Fintype.ofFinite _
  have hfiber (A : Z) : Nat.card (JointScalarFiber hk A.val) ≤ 2 ^ E := by
    obtain ⟨l, hl⟩ := hs A.val A.property
    exact card_jointScalarFiber_le hd hk A.val l hl
  have htotal : gWith (HasJointScalarChart d hk P) (2 ^ (((t + 1) + k) + d)) ≤ Nat.card Z * 2 ^ E := by
    calc
      _ ≤ Nat.card X := gWith_centralThirdLayerChart_le (JointScalarRelators hk P)
      _ ≤ Nat.card (JointScalarCode hk P) := Nat.card_le_card_of_injective encode hinj
      _ = ∑ A : Z, Nat.card (JointScalarFiber hk A.val) := Nat.card_sigma
      _ ≤ ∑ _A : Z, 2 ^ E := Finset.sum_le_sum fun A _ => hfiber A
      _ = _ := by simp [Nat.card_eq_fintype_card]
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · rw [@Nat.card_of_isEmpty Z hZ, zero_mul] at htotal
    exact htotal.trans (Nat.zero_le _)
  let A := hZ.some
  obtain ⟨l, hl⟩ := hs A.val A.property
  have hfit := jointScalar_savings_le hd hk A.val l hl
  calc
    _ ≤ Nat.card Z * 2 ^ E := htotal
    _ ≤ 2 ^ a * 2 ^ E := Nat.mul_le_mul_right _ hcount
    _ = _ := by
      rw [← pow_add]
      congr 1
      dsimp only [E, D]
      rw [Nat.add_mul k (t + 1) (d * (d + 1) / 2)]
      omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_jointScalarChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_jointScalarChart_le
