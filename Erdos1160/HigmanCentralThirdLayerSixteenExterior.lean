module

public import Erdos1160.HigmanBinaryRankTwoArrays
public import Erdos1160.HigmanJointThreeScalarCount

/-!
# The exterior rank-two case for a central third layer of order sixteen

The first scalar action is diagonal of rank two. An exterior column of
one of the other three actions gives extra Jacobi constraints on the
quotient coefficients.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

/-- All three actions have rank at most two, and one has an exterior column. -/
def HasSixteenRankTwoExteriorActions {d k : ℕ} (A : Fin 3 → Fin d → Fin k → ZMod 2) : Prop :=
  (∀ l, HasBinaryArrayRankAtMostTwo (A l)) ∧
    ∃ (l : Fin 3) (i : Fin d) (j : Fin k), 2 ≤ j.val ∧ A l i j = 1

/-- The diagonal action and three exterior-profile actions satisfy their Jacobi equations. -/
def SixteenRankTwoExteriorRelators {d k : ℕ} (hk : 2 ≤ k)
    (c : CentralThirdLayerRelatorData d k 4) : Prop :=
  (∀ i j, c.action i j 0 = diagonalCommutatorPairing hk i (Pi.single j 1)) ∧
    jacobiCoefficientMap (diagonalCommutatorPairing hk) (fun p => (c.coeff p).1) = 0 ∧
    HasSixteenRankTwoExteriorActions (fun l i j => c.action i j l.succ) ∧
    ∀ l : Fin 3,
      jacobiCoefficientMap (scalarArrayPairing (fun i j => c.action i j l.succ))
        (fun p => (c.coeff p).1) = 0

/-- Groups admitting the rank-two exterior chart with four central coordinates. -/
def HasSixteenRankTwoExteriorChart {k : ℕ} (d : ℕ) (hk : 2 ≤ k)
    (G : FiniteGrp.{0}) : Prop :=
  ∃ c : CentralThirdLayerRelatorData d k 4,
    SixteenRankTwoExteriorRelators hk c ∧ Nonempty (CentralThirdLayerChart c G)

private abbrev RankTwoArray (d k : ℕ) :=
  {A : Fin d → Fin k → ZMod 2 // HasBinaryArrayRankAtMostTwo A}

private abbrev ExteriorActions (d k : ℕ) :=
  {A : Fin 3 → Fin d → Fin k → ZMod 2 // HasSixteenRankTwoExteriorActions A}

private noncomputable abbrev ExteriorKernel {d k : ℕ} (hk : 2 ≤ k) (A : ExteriorActions d k) :=
  ⨅ l : Fin 3, (restrictedScalarJacobi hk (A.val l)).ker

private noncomputable abbrev ExteriorFiber {d k : ℕ} (hk : 2 ≤ k) (A : ExteriorActions d k) :=
  ↥(ExteriorKernel hk A) × (Idx d → Fin 4 → ZMod 2) × (Fin k → Fin 4 → ZMod 2)

private noncomputable abbrev ExteriorCode {d k : ℕ} (hk : 2 ≤ k) :=
  (A : ExteriorActions d k) × ExteriorFiber hk A

private theorem card_exteriorActions_le (d k : ℕ) :
    Nat.card (ExteriorActions d k) ≤ 2 ^ (6 * (d + k)) := by
  let code (A : ExteriorActions d k) : Fin 3 → RankTwoArray d k :=
    fun l => ⟨A.val l, A.property.1 l⟩
  have hinj : Function.Injective code := by
    intro A B h
    apply Subtype.ext
    funext l
    exact congrArg (fun z : Fin 3 → RankTwoArray d k => (z l).val) h
  calc
    _ ≤ Nat.card (Fin 3 → RankTwoArray d k) := Nat.card_le_card_of_injective code hinj
    _ = Nat.card (RankTwoArray d k) ^ 3 := by rw [Nat.card_fun, Nat.card_fin]
    _ ≤ (2 ^ (2 * (d + k))) ^ 3 := Nat.pow_le_pow_left (card_binaryRankAtMostTwoArray_le d k) 3
    _ = _ := by
      rw [← pow_mul]
      congr 1
      omega

private theorem exterior_action_rank {d k : ℕ} (hk : 2 ≤ k) (A : ExteriorActions d k) :
    ∃ l : Fin 3, (d - 1).choose 2 ≤
      Module.finrank (ZMod 2) (restrictedScalarJacobi hk (A.val l)).range := by
  obtain ⟨l, i, j, hj, hij⟩ := A.property.2
  exact ⟨l, choose_sub_one_two_le_finrank_range_restrictedJacobi_of_exterior hk
    (scalarArrayPairing (A.val l)) i j hj (by simpa only [scalarArrayPairing_apply_single] using hij)⟩

private theorem exterior_savings_le {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) (A : ExteriorActions d k) :
    (d - 2) ^ 2 + (d - 1).choose 2 ≤ k * (d * (d + 1) / 2) := by
  obtain ⟨l, hl⟩ := exterior_action_rank hk A
  have hfirst := finrank_ker_diagonalJacobi_add_choose hd hk
  have hsecond := (restrictedScalarJacobi hk (A.val l)).finrank_range_add_finrank_ker
  change _ + _ = Module.finrank (ZMod 2)
    (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker at hsecond
  have hs := sq_sub_two_le_jacobi_saving (r := 2) (by decide) hd
  omega

private theorem card_exteriorFiber_le {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k)
    (A : ExteriorActions d k) :
    Nat.card (ExteriorFiber hk A) ≤
      2 ^ (k * (d * (d + 1) / 2) - (d - 2) ^ 2 - (d - 1).choose 2 +
        4 * (d * (d + 1) / 2) + 4 * k) := by
  let D := d * (d + 1) / 2
  let E := k * D - (d - 2) ^ 2 - (d - 1).choose 2
  obtain ⟨l, hl⟩ := exterior_action_rank hk A
  have hsub : ExteriorKernel hk A ≤ (restrictedScalarJacobi hk (A.val l)).ker := iInf_le _ l
  have hker : Nat.card (ExteriorKernel hk A) ≤ 2 ^ E := by
    have h := card_ker_restrictedJacobi_le hd hk (scalarArrayPairing (A.val l)) hl
    refine (Nat.card_le_card_of_injective (Submodule.inclusion hsub)
      (Submodule.inclusion_injective hsub)).trans (h.trans ?_)
    apply Nat.pow_le_pow_right (by decide)
    exact Nat.sub_le_sub_right
      (Nat.sub_le_sub_left (sq_sub_two_le_jacobi_saving (r := 2) (by decide) hd) _) _
  calc
    _ = Nat.card (ExteriorKernel hk A) * ((2 ^ 4) ^ D * (2 ^ 4) ^ k) := by
      simp only [ExteriorFiber, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
        Nat.card_eq_fintype_card (α := Idx d), card_idx, D]
    _ ≤ 2 ^ E * ((2 ^ 4) ^ D * (2 ^ 4) ^ k) := Nat.mul_le_mul_right _ hker
    _ = _ := by simp only [← pow_mul, ← pow_add, E, D, Nat.add_assoc]

/-- The fixed-profile exterior count saves the first diagonal Jacobi rank and
one independent Jacobi constraint for every strict pair avoiding a vertex. -/
theorem gWith_sixteenRankTwoExteriorChart_le {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    gWith (HasSixteenRankTwoExteriorChart d hk) (2 ^ ((4 + k) + d)) ≤
      2 ^ ((k + 4) * (d * (d + 1) / 2) + 4 * k + 6 * (d + k) -
        (d - 2) ^ 2 - (d - 1).choose 2) := by
  classical
  let X := {c : CentralThirdLayerRelatorData d k 4 // SixteenRankTwoExteriorRelators hk c}
  let code (c : X) : ExteriorCode (d := d) hk :=
    ⟨⟨fun l i j => c.val.action i j l.succ, c.property.2.2.1⟩,
      ⟨⟨fun p => (c.val.coeff p).1, c.property.2.1⟩,
        (Submodule.mem_iInf _).mpr fun l => LinearMap.mem_ker.mpr (c.property.2.2.2 l)⟩,
      (fun p => (c.val.coeff p).2), c.val.lowerSquare⟩
  have hinj : Function.Injective code := by
    intro c c' h
    apply Subtype.ext
    have hfst := congrArg (fun q : ExteriorCode (d := d) hk => q.2.1.val.val) h
    have hsnd := congrArg (fun q : ExteriorCode (d := d) hk => q.2.2.1) h
    have hlow := congrArg (fun q : ExteriorCode (d := d) hk => q.2.2.2) h
    have hfree := congrArg (fun q : ExteriorCode (d := d) hk => q.1.val) h
    have hc : c.val.coeff = c'.val.coeff :=
      funext fun p => Prod.ext (congrFun hfst p) (congrFun hsnd p)
    have ha : c.val.action = c'.val.action := by
      funext i j l
      refine Fin.cases ?_ (fun a => ?_) l
      · exact (c.property.1 i j).trans (c'.property.1 i j).symm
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
  let E := k * D - (d - 2) ^ 2 - (d - 1).choose 2 + 4 * D + 4 * k
  let : Fintype (ExteriorActions d k) := Fintype.ofFinite _
  have hcount (A : ExteriorActions d k) : Nat.card (ExteriorFiber hk A) ≤ 2 ^ E :=
    card_exteriorFiber_le hd hk A
  have htotal :
      gWith (HasSixteenRankTwoExteriorChart d hk) (2 ^ ((4 + k) + d)) ≤
        Nat.card (ExteriorActions d k) * 2 ^ E := by
    calc
      _ ≤ Nat.card X := gWith_centralThirdLayerChart_le (SixteenRankTwoExteriorRelators hk)
      _ ≤ Nat.card (ExteriorCode (d := d) hk) := Nat.card_le_card_of_injective code hinj
      _ = ∑ A : ExteriorActions d k, Nat.card (ExteriorFiber hk A) := Nat.card_sigma
      _ ≤ ∑ _A : ExteriorActions d k, 2 ^ E := Finset.sum_le_sum fun A _ => hcount A
      _ = _ := by simp [Nat.card_eq_fintype_card]
  rcases isEmpty_or_nonempty (ExteriorActions d k) with hA | hA
  · rw [@Nat.card_of_isEmpty (ExteriorActions d k) hA, zero_mul] at htotal
    exact htotal.trans (Nat.zero_le _)
  have hfit := exterior_savings_le hd hk hA.some
  calc
    _ ≤ Nat.card (ExteriorActions d k) * 2 ^ E := htotal
    _ ≤ 2 ^ (6 * (d + k)) * 2 ^ E := Nat.mul_le_mul_right _ (card_exteriorActions_le d k)
    _ = _ := by
      rw [← pow_add]
      congr 1
      dsimp only [E, D]
      rw [Nat.add_mul]
      omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_sixteenRankTwoExteriorChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_sixteenRankTwoExteriorChart_le
