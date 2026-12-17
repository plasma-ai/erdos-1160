module

public import Erdos1160.BinaryArraySupport
public import Erdos1160.HigmanBinaryRankBoundedArrays
public import Erdos1160.HigmanJointThreeScalarCount

/-!
# Counts for a central third layer of order sixteen

A normalized first scalar action imposes diagonal Jacobi equations.
The other actions either use only its lower columns or add a Jacobi
saving from an exterior column.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- All three remaining actions vanish outside the first `r` lower columns. -/
def HasSixteenSupportedActions {d k : ℕ} (r : ℕ) (A : Fin 3 → Fin d → Fin k → ZMod 2) : Prop :=
  ∀ l i j, r ≤ j.val → A l i j = 0

/-- The three remaining actions have rank at most `r` and an exterior entry is nonzero. -/
def HasSixteenExteriorActions {d k : ℕ} (r : ℕ) (A : Fin 3 → Fin d → Fin k → ZMod 2) : Prop :=
  (∀ l, HasBinaryArrayRankAtMost r (A l)) ∧
    ∃ (l : Fin 3) (i : Fin d) (j : Fin k), r ≤ j.val ∧ A l i j = 1

/-- The first action is diagonal and all four scalar actions satisfy Jacobi. -/
def SixteenJointRelators {d k r : ℕ} (hk : r ≤ k) (P : (Fin 3 → Fin d → Fin k → ZMod 2) → Prop)
    (c : CentralThirdLayerRelatorData d k 4) : Prop :=
  DiagonalFirstScalarRelators hk c ∧ P (fun l i j => c.action i j l.succ) ∧
    ∀ l : Fin 3,
      jacobiCoefficientMap (scalarArrayPairing (fun i j => c.action i j l.succ))
        (fun p => (c.coeff p).1) = 0

/-- Groups admitting a joint chart with the prescribed actions. -/
def HasSixteenJointChart {k r : ℕ} (d : ℕ) (hk : r ≤ k)
    (P : (Fin 3 → Fin d → Fin k → ZMod 2) → Prop) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : CentralThirdLayerRelatorData d k 4,
    SixteenJointRelators hk P c ∧ Nonempty (CentralThirdLayerChart c G)

/-- Joint relators with all three additional actions supported in the first columns. -/
abbrev SixteenSupportedRelators {d k r : ℕ} (hk : r ≤ k) :=
  SixteenJointRelators (d := d) hk (HasSixteenSupportedActions r)

/-- Joint relators with bounded action ranks and an exterior entry. -/
abbrev SixteenExteriorRelators {d k r : ℕ} (hk : r ≤ k) :=
  SixteenJointRelators (d := d) hk (HasSixteenExteriorActions r)

/-- The supported chart for a central layer of order sixteen. -/
abbrev HasSixteenSupportedChart {k r : ℕ} (d : ℕ) (hk : r ≤ k) :=
  HasSixteenJointChart d hk (HasSixteenSupportedActions r)

/-- The exterior chart for a central layer of order sixteen. -/
abbrev HasSixteenExteriorChart {k r : ℕ} (d : ℕ) (hk : r ≤ k) :=
  HasSixteenJointChart d hk (HasSixteenExteriorActions r)

private theorem card_threeActions_le {d k a : ℕ} (P : (Fin 3 → Fin d → Fin k → ZMod 2) → Prop)
    (Q : (Fin d → Fin k → ZMod 2) → Prop) (hP : ∀ A, P A → ∀ l, Q (A l))
    (hQ : Nat.card {A // Q A} ≤ 2 ^ a) : Nat.card {A // P A} ≤ 2 ^ (3 * a) := by
  let encode (A : {A // P A}) : Fin 3 → {B // Q B} := fun l => ⟨A.val l, hP A.val A.property l⟩
  have hinj : Function.Injective encode := by
    intro A B h
    apply Subtype.ext
    funext l
    exact congrArg (fun z : Fin 3 → {B // Q B} => (z l).val) h
  calc
    _ ≤ Nat.card (Fin 3 → {A // Q A}) := Nat.card_le_card_of_injective encode hinj
    _ = Nat.card {A // Q A} ^ 3 := by rw [Nat.card_fun, Nat.card_fin]
    _ ≤ (2 ^ a) ^ 3 := Nat.pow_le_pow_left hQ 3
    _ = _ := by rw [← pow_mul, Nat.mul_comm a 3]

private theorem card_sixteenSupportedActions_le {d k r : ℕ} (hk : r ≤ k) :
    Nat.card {A : Fin 3 → Fin d → Fin k → ZMod 2 // HasSixteenSupportedActions r A} ≤
      2 ^ (3 * d * r) := by
  rw [Nat.mul_assoc]
  apply card_threeActions_le _ (HasBinaryArraySupport d r) _ (card_binaryArrays_with_support_le le_rfl hk)
  intro A hA l i j hij
  exact hA l i j (hij.resolve_left (Nat.not_le_of_gt i.isLt))

private theorem card_sixteenExteriorActions_le (d k r : ℕ) :
    Nat.card {A : Fin 3 → Fin d → Fin k → ZMod 2 // HasSixteenExteriorActions r A} ≤
      2 ^ min (3 * r * (d + k)) (3 * d * k) := by
  have hRank : Nat.card {A : Fin 3 → Fin d → Fin k → ZMod 2 // HasSixteenExteriorActions r A} ≤
      2 ^ (3 * r * (d + k)) := by
    rw [Nat.mul_assoc]
    exact card_threeActions_le _ (HasBinaryArrayRankAtMost r) (fun _ hA => hA.1)
      (card_binaryRankBoundedArray_le r d k)
  have hAll : Nat.card {A : Fin 3 → Fin d → Fin k → ZMod 2 // HasSixteenExteriorActions r A} ≤
      2 ^ (3 * d * k) := calc
    _ ≤ Nat.card (Fin 3 → Fin d → Fin k → ZMod 2) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = _ := by
      simp only [Nat.card_fun, Nat.card_fin, Nat.card_zmod, ← pow_mul]
      congr 1
      ac_rfl
  rcases le_total (3 * r * (d + k)) (3 * d * k) with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

private noncomputable abbrev JointFourKernel {d k r : ℕ} (hk : r ≤ k)
    (A : Fin 3 → Fin d → Fin k → ZMod 2) :=
  ⨅ l : Fin 3, (restrictedScalarJacobi hk (A l)).ker

private noncomputable abbrev JointFourFiber {d k r : ℕ} (hk : r ≤ k)
    (A : Fin 3 → Fin d → Fin k → ZMod 2) :=
  ↥(JointFourKernel hk A) × (Idx d → Fin 4 → ZMod 2) × (Fin k → Fin 4 → ZMod 2)

private noncomputable abbrev JointFourCode {d k r : ℕ} (hk : r ≤ k)
    (P : (Fin 3 → Fin d → Fin k → ZMod 2) → Prop) :=
  (A : {A // P A}) × JointFourFiber hk A.val

private theorem jointFour_savings_le {d k r s : ℕ} (hd : r ≤ d) (hk : r ≤ k)
    (A : Fin 3 → Fin d → Fin k → ZMod 2) (l : Fin 3)
    (hs : s ≤ Module.finrank (ZMod 2) (restrictedScalarJacobi hk (A l)).range) :
    d.choose 3 - (d - r).choose 3 + s ≤ k * (d * (d + 1) / 2) := by
  have hfirst := finrank_ker_diagonalJacobi_add_choose hd hk
  have hsecond := (restrictedScalarJacobi hk (A l)).finrank_range_add_finrank_ker
  change _ + _ = Module.finrank (ZMod 2)
    (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker at hsecond
  omega

private theorem card_jointFourFiber_le {d k r s : ℕ} (hd : r ≤ d) (hk : r ≤ k)
    (A : Fin 3 → Fin d → Fin k → ZMod 2) (l : Fin 3)
    (hs : s ≤ Module.finrank (ZMod 2) (restrictedScalarJacobi hk (A l)).range) :
    Nat.card (JointFourFiber hk A) ≤
      2 ^ (k * (d * (d + 1) / 2) - (d.choose 3 - (d - r).choose 3) - s +
        4 * (d * (d + 1) / 2) + 4 * k) := by
  let D := d * (d + 1) / 2
  let E := k * D - (d.choose 3 - (d - r).choose 3) - s
  have hsub : JointFourKernel hk A ≤ (restrictedScalarJacobi hk (A l)).ker := iInf_le _ l
  have hker : Nat.card (JointFourKernel hk A) ≤ 2 ^ E :=
    (Nat.card_le_card_of_injective (Submodule.inclusion hsub) (Submodule.inclusion_injective hsub)).trans
      (card_ker_restrictedJacobi_le hd hk (scalarArrayPairing (A l)) hs)
  calc
    _ = Nat.card (JointFourKernel hk A) * ((2 ^ 4) ^ D * (2 ^ 4) ^ k) := by
      simp only [JointFourFiber, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
        Nat.card_eq_fintype_card (α := Idx d), card_idx, D]
    _ ≤ 2 ^ E * ((2 ^ 4) ^ D * (2 ^ 4) ^ k) := Nat.mul_le_mul_right _ hker
    _ = _ := by simp only [← pow_mul, ← pow_add, E, D, Nat.add_assoc]

/-- The action table count and the rank of one restricted Jacobi map bound the chart count. -/
theorem gWith_sixteenJointChart_le {d k r a s : ℕ} (hd : r ≤ d) (hk : r ≤ k)
    (P : (Fin 3 → Fin d → Fin k → ZMod 2) → Prop) (hcount : Nat.card {A // P A} ≤ 2 ^ a)
    (hs : ∀ A, P A → ∃ l : Fin 3, s ≤ Module.finrank (ZMod 2) (restrictedScalarJacobi hk (A l)).range) :
    gWith (HasSixteenJointChart d hk P) (2 ^ ((4 + k) + d)) ≤
      2 ^ ((k + 4) * (d * (d + 1) / 2) + 4 * k + a - (d.choose 3 - (d - r).choose 3) - s) := by
  classical
  let X := {c : CentralThirdLayerRelatorData d k 4 // SixteenJointRelators hk P c}
  let encode (c : X) : JointFourCode hk P :=
    ⟨⟨fun l i j => c.val.action i j l.succ, c.property.2.1⟩,
      ⟨⟨fun p => (c.val.coeff p).1, c.property.1.2⟩,
        (Submodule.mem_iInf _).mpr fun l => LinearMap.mem_ker.mpr (c.property.2.2 l)⟩,
      (fun p => (c.val.coeff p).2), c.val.lowerSquare⟩
  have hinj : Function.Injective encode := by
    intro c c' h
    apply Subtype.ext
    have hfst := congrArg (fun q : JointFourCode hk P => q.2.1.val.val) h
    have hsnd := congrArg (fun q : JointFourCode hk P => q.2.2.1) h
    have hlow := congrArg (fun q : JointFourCode hk P => q.2.2.2) h
    have hfree := congrArg (fun q : JointFourCode hk P => q.1.val) h
    have hc : c.val.coeff = c'.val.coeff :=
      funext fun p => Prod.ext (congrFun hfst p) (congrFun hsnd p)
    have ha : c.val.action = c'.val.action := by
      funext i j l
      refine Fin.cases ?_ (fun a => ?_) l
      · exact (c.property.1.1 i j).trans (c'.property.1.1 i j).symm
      · exact congrArg (fun A : Fin 3 → Fin d → Fin k → ZMod 2 => A a i j) hfree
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
  let E := k * D - (d.choose 3 - (d - r).choose 3) - s + 4 * D + 4 * k
  let Z := {A // P A}
  let : Fintype Z := Fintype.ofFinite _
  have hfiber (A : Z) : Nat.card (JointFourFiber hk A.val) ≤ 2 ^ E := by
    obtain ⟨l, hl⟩ := hs A.val A.property
    exact card_jointFourFiber_le hd hk A.val l hl
  have htotal : gWith (HasSixteenJointChart d hk P) (2 ^ ((4 + k) + d)) ≤ Nat.card Z * 2 ^ E := by
    calc
      _ ≤ Nat.card X := gWith_centralThirdLayerChart_le (SixteenJointRelators hk P)
      _ ≤ Nat.card (JointFourCode hk P) := Nat.card_le_card_of_injective encode hinj
      _ = ∑ A : Z, Nat.card (JointFourFiber hk A.val) := Nat.card_sigma
      _ ≤ ∑ _A : Z, 2 ^ E := Finset.sum_le_sum fun A _ => hfiber A
      _ = _ := by simp [Nat.card_eq_fintype_card]
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · rw [@Nat.card_of_isEmpty Z hZ, zero_mul] at htotal
    exact htotal.trans (Nat.zero_le _)
  let A := hZ.some
  obtain ⟨l, hl⟩ := hs A.val A.property
  have hfit := jointFour_savings_le hd hk A.val l hl
  calc
    _ ≤ Nat.card Z * 2 ^ E := htotal
    _ ≤ 2 ^ a * 2 ^ E := Nat.mul_le_mul_right _ hcount
    _ = _ := by
      rw [← pow_add]
      congr 1
      dsimp only [E, D]
      rw [Nat.add_mul]
      omega

/-- The supported actions are determined by their first `r` columns. -/
theorem gWith_sixteenSupportedChart_le {d k r : ℕ} (hd : r ≤ d) (hk : r ≤ k) :
    gWith (HasSixteenSupportedChart d hk) (2 ^ ((4 + k) + d)) ≤
      2 ^ ((k + 4) * (d * (d + 1) / 2) + 4 * k + 3 * d * r - (d.choose 3 - (d - r).choose 3)) :=
  gWith_sixteenJointChart_le (s := 0) hd hk _ (card_sixteenSupportedActions_le hk)
    (fun _ _ => ⟨0, Nat.zero_le _⟩)

/-- An exterior column gives extra independent Jacobi equations. The three
remaining arrays can be counted by their bounded rank or by all entries. -/
theorem gWith_sixteenExteriorChart_le {d k r : ℕ} (hd : r ≤ d) (hk : r ≤ k) :
    gWith (HasSixteenExteriorChart d hk) (2 ^ ((4 + k) + d)) ≤
      2 ^ ((k + 4) * (d * (d + 1) / 2) + 4 * k + min (3 * r * (d + k)) (3 * d * k) -
        (d.choose 3 - (d - r).choose 3) - (d - 1).choose 2) := by
  apply gWith_sixteenJointChart_le hd hk _ (card_sixteenExteriorActions_le d k r)
  intro A hA
  obtain ⟨l, i, j, hj, hij⟩ := hA.2
  exact ⟨l, choose_sub_one_two_le_finrank_range_restrictedJacobi_of_exterior hk
    (scalarArrayPairing (A l)) i j hj (by simpa only [scalarArrayPairing_apply_single] using hij)⟩

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_sixteenSupportedChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_sixteenSupportedChart_le

/-- info: 'Erdos1160.Higman.gWith_sixteenExteriorChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_sixteenExteriorChart_le
