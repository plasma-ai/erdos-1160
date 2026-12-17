module

public import Erdos1160.ExponentTwoLayerChainCoverage
import all Erdos1160.ExponentTwoLayerBranching
import all Erdos1160.ExponentTwoLayerChains
import all Erdos1160.ExponentTwoLayerChainCoverage
import Mathlib.Tactic.Ring

/-!
# Chains of successive index-two subgroups

At codimension one, a subspace is determined by a linear functional to
the binary field. The branching bound therefore needs no constant factor.
-/

@[expose] public section

namespace Erdos1160

universe u

variable {G : Type u} [Group G]

/-- The index-two children number at most the characters of the layer. -/
theorem card_exponentTwoLayerChild_one_le (R : Subgroup G) [R.Normal] [Group.FG R] :
    Nat.card (ExponentTwoLayerChild R 1) ≤
      2 ^ Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) := by
  let _ := finite_exponentTwoLayerSpace R
  let _ : Finite (BinaryCoordinates 1 ≃ₗ[ZMod 2] BinaryCoordinates 1) :=
    Finite.of_injective DFunLike.coe DFunLike.coe_injective
  rw [card_exponentTwoIntermediate_relIndex]
  have hpos : 1 ≤ Nat.card (BinaryCoordinates 1 ≃ₗ[ZMod 2] BinaryCoordinates 1) :=
    Nat.card_pos
  have h := card_binaryCodimension_mul_card_linearEquiv_le (V := ExponentTwoLayerSpace R) 1
  have hfirst := Nat.mul_le_mul_left (Nat.card (BinaryCodimension (ExponentTwoLayerSpace R) 1)) hpos
  rw [mul_one] at hfirst
  rw [one_mul] at h
  exact hfirst.trans h

/-- Count chains of index-two descents from a bound on the first layer dimension. -/
theorem card_exponentTwoLayerSingleStepChains_le [Group.FG G] {ι : Type*} [Finite ι] (x : ι → G)
    (hx : Subgroup.closure (Set.range x) = ⊤) (t : ℕ)
    (R : Subgroup G) [R.Normal] [R.FiniteIndex] (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G))
    (mu : ℕ) (hmu : Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) ≤ mu) :
    Nat.card (ExponentTwoLayerChains (List.replicate t 1) R) ≤
      2 ^ (t * mu + Nat.card ι * t.choose 2) := by
  induction t generalizing R mu with
  | zero => simp [ExponentTwoLayerChains]
  | succ t ih =>
    classical
    let _ := finite_exponentTwoLayerChild R 1
    let _ := Fintype.ofFinite (ExponentTwoLayerChild R 1)
    let _ : ∀ N : ExponentTwoLayerChild R 1, Finite (ExponentTwoLayerChains (List.replicate t 1) N.1.1) :=
      fun N => by
        let _ := exponentTwoLayerChild_normal N
        let _ := exponentTwoLayerChild_finiteIndex N
        exact finite_exponentTwoLayerChains (List.replicate t 1) N.1.1
    let B := 2 ^ (t * (mu + Nat.card ι) + Nat.card ι * t.choose 2)
    have htail (N : ExponentTwoLayerChild R 1) :
        Nat.card (ExponentTwoLayerChains (List.replicate t 1) N.1.1) ≤ B := by
      let _ := exponentTwoLayerChild_normal N
      let _ := exponentTwoLayerChild_finiteIndex N
      have hstep := exponentTwoLayer_finrank_le_of_finiteIndex x N.1.2.2 N.1.2.1 hPhi hx N.2
      rw [one_mul] at hstep
      exact ih N.1.1 (N.1.2.2.trans hPhi) _ (hstep.trans (Nat.add_le_add_right hmu _))
    have hfirst : Nat.card (ExponentTwoLayerChild R 1) ≤ 2 ^ mu :=
      (card_exponentTwoLayerChild_one_le R).trans (Nat.pow_le_pow_right (by decide) hmu)
    calc
      Nat.card (ExponentTwoLayerChains (List.replicate (t + 1) 1) R) =
          ∑ N : ExponentTwoLayerChild R 1, Nat.card (ExponentTwoLayerChains (List.replicate t 1) N.1.1) :=
        Nat.card_sigma
      _ ≤ ∑ _N : ExponentTwoLayerChild R 1, B := Finset.sum_le_sum fun N _ => htail N
      _ = Nat.card (ExponentTwoLayerChild R 1) * B := by simp [Nat.card_eq_fintype_card]
      _ ≤ 2 ^ mu * B := Nat.mul_le_mul_right _ hfirst
      _ = _ := by
        simp only [B, ← pow_add, Nat.choose_succ_succ, Nat.choose_one_right]
        congr 1
        ring

/-- Count normal subgroups of prescribed index by chains of index-two descents. -/
theorem card_exponentTwoNormalKernels_singleStep_le [Group.FG G] {ι : Type*} [Finite ι] (x : ι → G)
    (hx : Subgroup.closure (Set.range x) = ⊤) (R : Subgroup G) [R.Normal]
    (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G)) {s : ℕ} (hR : R.index = 2 ^ s)
    (mu : ℕ) (hmu : Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) ≤ mu) (t : ℕ) :
    Nat.card {N : Subgroup G // N.Normal ∧ N ≤ R ∧ N.relIndex R = 2 ^ t} ≤
      2 ^ (t * mu + Nat.card ι * t.choose 2) := by
  let _ : R.FiniteIndex := ⟨hR ▸ (Nat.two_pow_pos s).ne'⟩
  let _ := finite_exponentTwoLayerChains (List.replicate t 1) R
  let f := exponentTwoNormalKernelsEmbedding R hR t
  exact (Nat.card_le_card_of_injective f f.injective).trans
    (card_exponentTwoLayerSingleStepChains_le x hx t R hPhi mu hmu)

end Erdos1160

/-- info: 'Erdos1160.card_exponentTwoLayerChild_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1160.card_exponentTwoLayerChild_one_le

/-- info: 'Erdos1160.card_exponentTwoLayerSingleStepChains_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1160.card_exponentTwoLayerSingleStepChains_le

/-- info: 'Erdos1160.card_exponentTwoNormalKernels_singleStep_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1160.card_exponentTwoNormalKernels_singleStep_le
