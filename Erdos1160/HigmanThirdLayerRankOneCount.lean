module

public import Erdos1160.BinaryAlternatingBasis
public import Erdos1160.HigmanAbelianKernel
public import Erdos1160.HigmanJacobiRank
public import Erdos1160.HigmanRankOneResidualCount
public import Erdos1160.HigmanThirdLayerChart

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160.Higman

variable {d k : ℕ}

/-- Interpret a relator coordinate as an element of the fixed abelian kernel. -/
def rankOneThirdLayerCoordinateEquiv (s : Fin k → ZMod 2) :
    ThirdLayerCoordinate k ≃ Additive (AbelianKernel s) :=
  (abelianKernelEquivProd s).symm.trans Additive.ofMul

/-- The first binary coordinate of the lower layer in rank-one coordinates. -/
def rankOneThirdLayerSigma (hk : 1 ≤ k) (s : Fin k → ZMod 2) :
    Additive (AbelianKernel s) →+ ZMod 2 :=
  (AddMonoidHom.mk' (fun w : Fin k → ZMod 2 => w ⟨0, hk⟩) (fun _ _ => rfl)).comp
    (abelianKernelFirst s)

theorem rankOneThirdLayerSigma_surjective (hk : 1 ≤ k) (s : Fin k → ZMod 2) :
    Function.Surjective (rankOneThirdLayerSigma hk s) := by
  intro v
  obtain ⟨x, hx⟩ := abelianKernelFirst_surjective s (fun _ => v)
  exact ⟨x, congrFun hx ⟨0, hk⟩⟩

@[simp]
theorem rankOneThirdLayerSigma_z (hk : 1 ≤ k) (s : Fin k → ZMod 2) :
    rankOneThirdLayerSigma hk s (abelianKernelOmegaZ s).val = 0 := rfl

/-- The alternating normal form on the hyperplane basis uses indices starting at zero. -/
def rankOneThirdLayerValue (t : ℕ) (p : RankOneHPair d) : ZMod 2 :=
  binaryAlternatingEntry t (p.val.val.1.val - 1) (p.val.val.2.val - 1)

/-- A normalized rank-one action and the two prescribed coordinates of each strict
hyperplane relator. -/
def RankOneThirdLayerRelators (hk : 1 ≤ k) (t : ℕ) (c : ThirdLayerRelatorData d k) : Prop :=
  c.action = (fun i j => diagonalCommutatorPairing hk i (Pi.single j 1)) ∧
    ∀ p : RankOneHPair d, ∃ x : binaryOmega (Additive (AbelianKernel c.lowerSquare)),
      x.val = rankOneThirdLayerCoordinateEquiv c.lowerSquare (c.coeff p.val) ∧
      rankOneThirdLayerSigma hk c.lowerSquare x.val = 0 ∧
      abelianKernelLambda c.lowerSquare x = rankOneThirdLayerValue t p

/-- Groups admitting a chart with the prescribed rank-one action and alternating form. -/
def HasRankOneThirdLayerChart (d : ℕ) (hk : 1 ≤ k) (t : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : ThirdLayerRelatorData d k, RankOneThirdLayerRelators hk t c ∧ Nonempty (ThirdLayerChart c G)

/-- Varying the lower squares costs `2^k`. Each hyperplane pair saves two bits
once the alternating form parameter is fixed. -/
theorem gWith_rankOneThirdLayerChart_le (hk : 1 ≤ k) (t : ℕ) :
    gWith (HasRankOneThirdLayerChart d hk t) (2 ^ ((k + 1) + d)) ≤
      2 ^ k * 2 ^ ((k + 1) * d * (d + 1) / 2 - 2 * (d - 1).choose 2) := by
  classical
  let X := {c : ThirdLayerRelatorData d k // RankOneThirdLayerRelators hk t c}
  let Y (s : Fin k → ZMod 2) := RankOneResidualChart (binaryOmega (Additive (AbelianKernel s)))
    (rankOneThirdLayerSigma hk s) (abelianKernelLambda s) (rankOneThirdLayerValue (d := d) t)
  let B := 2 ^ ((k + 1) * d * (d + 1) / 2 - 2 * (d - 1).choose 2)
  let e (c : X) : Σ s, Y s :=
    ⟨c.val.lowerSquare, ⟨fun p => rankOneThirdLayerCoordinateEquiv c.val.lowerSquare (c.val.coeff p),
      c.property.2⟩⟩
  have he : Function.Injective e := by
    rintro ⟨⟨a, s, action⟩, ha⟩ ⟨⟨b, s', action'⟩, hb⟩ heq
    have hs : s = s' := congrArg Sigma.fst heq
    subst s'
    have hY : (⟨fun p => rankOneThirdLayerCoordinateEquiv s (a p), ha.2⟩ : Y s) =
        ⟨fun p => rankOneThirdLayerCoordinateEquiv s (b p), hb.2⟩ :=
      eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    have hc : a = b := funext fun p => (rankOneThirdLayerCoordinateEquiv s).injective
      (congrFun (congrArg Subtype.val hY) p)
    have hact : action = action' := ha.1.trans hb.1.symm
    cases hc
    cases hact
    rfl
  have hY (s : Fin k → ZMod 2) : Nat.card (Y s) ≤ B :=
    card_rankOneResidualChart_le (A := Additive (AbelianKernel s)) hk (card_abelianKernel s) _ _
      (rankOneThirdLayerSigma_surjective hk s) _ _ (rankOneThirdLayerSigma_z hk s)
      (abelianKernelLambda_z s) _
  calc
    _ ≤ Nat.card X := gWith_thirdLayerChart_le (RankOneThirdLayerRelators hk t)
    _ ≤ Nat.card (Σ s, Y s) := Nat.card_le_card_of_injective e he
    _ = ∑ s, Nat.card (Y s) := Nat.card_sigma
    _ ≤ ∑ _s : Fin k → ZMod 2, B := Finset.sum_le_sum fun s _ => hY s
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_fin, ZMod.card]
      rfl

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_rankOneThirdLayerChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_rankOneThirdLayerChart_le
