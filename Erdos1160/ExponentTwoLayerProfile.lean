module

public import Erdos1160.ExponentTwoLayerChainCoverage

@[expose] public section

open Subgroup

namespace Erdos1160

variable {G : Type*} [Group G]

/-- Relations whose first image has codimension `k` and total codimension `k + s`
below the starting subgroup `R`. -/
abbrev ExponentTwoProfileKernels (R : Subgroup G) (k s : ℕ) :=
  {N : Subgroup G // N.Normal ∧ N ≤ R ∧ N.relIndex R = 2 ^ (k + s) ∧
    (N ⊔ exponentTwoLayer R).relIndex R = 2 ^ k}

private abbrev ProfileTail (M : Subgroup G) (s : ℕ) :=
  {N : Subgroup G // N.Normal ∧ N ≤ M ∧ N.relIndex M = 2 ^ s}

private def exponentTwoProfileEmbedding (R : Subgroup G) [R.Normal] (k s : ℕ) :
    ExponentTwoProfileKernels R k s ↪
      ((M : ExponentTwoLayerChild R k) × ProfileTail M.1.1 s) where
  toFun N := by
    let H := N.1 ⊔ exponentTwoLayer R
    have hHR : H ≤ R := sup_le N.2.2.1 (exponentTwoLayer_le R)
    let M : ExponentTwoLayerChild R k := ⟨⟨H, le_sup_right, hHR⟩, N.2.2.2.2⟩
    have htail : N.1.relIndex H = 2 ^ s := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos k)
      calc
        N.1.relIndex H * 2 ^ k = N.1.relIndex H * H.relIndex R :=
          congrArg (N.1.relIndex H * ·) N.2.2.2.2.symm
        _ = N.1.relIndex R := relIndex_mul_relIndex N.1 H R le_sup_left hHR
        _ = 2 ^ (k + s) := N.2.2.2.1
        _ = 2 ^ s * 2 ^ k := by rw [pow_add, mul_comm]
    exact ⟨M, ⟨N.1, N.2.1, le_sup_left, htail⟩⟩
  inj' := fun N N' h => Subtype.ext <|
    congrArg (fun p : (M : ExponentTwoLayerChild R k) × ProfileTail M.1.1 s => p.2.1) h

private theorem finite_profileChild [Group.FG G] (R : Subgroup G) [R.Normal] {a : ℕ}
    (hR : R.index = 2 ^ a) (k : ℕ) : Finite (ExponentTwoLayerChild R k) := by
  let _ := finite_exponentTwoNormalKernels R hR k
  let f (M : ExponentTwoLayerChild R k) : ProfileTail R k :=
    ⟨M.1.1, exponentTwoIntermediate_normal R M.1, M.1.2.2, M.2⟩
  exact Finite.of_injective f fun M N h => Subtype.ext (Subtype.ext (congrArg (fun p : ProfileTail R k => p.1) h))

private theorem profileChild_index {R : Subgroup G} {a k : ℕ} (hR : R.index = 2 ^ a)
    (M : ExponentTwoLayerChild R k) : M.1.1.index = 2 ^ (k + a) := by
  rw [← relIndex_mul_index M.1.2.2, M.2, hR, pow_add]

/-- The relation kernels with a prescribed first layer and total codimension form a finite type. -/
theorem finite_exponentTwoProfileKernels [Group.FG G] (R : Subgroup G) [R.Normal] {a : ℕ}
    (hR : R.index = 2 ^ a) (k s : ℕ) : Finite (ExponentTwoProfileKernels R k s) := by
  let _ := finite_profileChild R hR k
  let _ (M : ExponentTwoLayerChild R k) : Finite (ProfileTail M.1.1 s) := by
    let _ := exponentTwoIntermediate_normal R M.1
    exact finite_exponentTwoNormalKernels M.1.1 (profileChild_index hR M) s
  exact Finite.of_injective _ (exponentTwoProfileEmbedding R k s).injective

/-- Count the first-layer image and remaining relations separately. The first image
pays the Gaussian codimension bound and Ganea's recurrence applies within each fiber. -/
theorem card_exponentTwoProfileKernels_le [Group.FG G] {ι : Type*} [Finite ι] (x : ι → G)
    (hx : closure (Set.range x) = ⊤) (R : Subgroup G) [R.Normal] {a : ℕ}
    (hR : R.index = 2 ^ a) (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G))
    (mu : ℕ) (hmu : Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) ≤ mu) (k s : ℕ) :
    Nat.card (ExponentTwoProfileKernels R k s) ≤
      (4 * 2 ^ (k * (mu - k))) *
        (4 ^ s * 2 ^ ((mu + Nat.card ι * k) * s + Nat.card ι * (s ^ 2 - s) / 2)) := by
  classical
  let _ : R.FiniteIndex := ⟨hR ▸ Nat.two_pow_pos a |>.ne'⟩
  let _ := finite_profileChild R hR k
  let _ := Fintype.ofFinite (ExponentTwoLayerChild R k)
  let _ (M : ExponentTwoLayerChild R k) : Finite (ProfileTail M.1.1 s) := by
    let _ := exponentTwoIntermediate_normal R M.1
    exact finite_exponentTwoNormalKernels M.1.1 (profileChild_index hR M) s
  let B := 4 ^ s * 2 ^ ((mu + Nat.card ι * k) * s + Nat.card ι * (s ^ 2 - s) / 2)
  have htail (M : ExponentTwoLayerChild R k) : Nat.card (ProfileTail M.1.1 s) ≤ B := by
    let _ := exponentTwoIntermediate_normal R M.1
    have hM := profileChild_index hR M
    let _ : M.1.1.FiniteIndex := ⟨hM ▸ Nat.two_pow_pos (k + a) |>.ne'⟩
    have hstep := exponentTwoLayer_finrank_le_of_finiteIndex x M.1.2.2 M.1.2.1 hPhi hx M.2
    have hMmu : Module.finrank (ZMod 2) (ExponentTwoLayerSpace M.1.1) ≤ mu + Nat.card ι * k := by
      rw [Nat.mul_comm (Nat.card ι) k]
      exact hstep.trans (Nat.add_le_add_right hmu _)
    exact card_exponentTwoNormalKernels_le x hx M.1.1 (M.1.2.2.trans hPhi) hM _ hMmu s
  have hfirst : Nat.card (ExponentTwoLayerChild R k) ≤ 4 * 2 ^ (k * (mu - k)) :=
    (card_exponentTwoIntermediate_relIndex_le_four_mul_pow R k).trans <|
      Nat.mul_le_mul_left _ <| Nat.pow_le_pow_right (by decide) <|
        Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hmu k)
  calc
    Nat.card (ExponentTwoProfileKernels R k s) ≤
        Nat.card ((M : ExponentTwoLayerChild R k) × ProfileTail M.1.1 s) :=
      Nat.card_le_card_of_injective _ (exponentTwoProfileEmbedding R k s).injective
    _ = ∑ M : ExponentTwoLayerChild R k, Nat.card (ProfileTail M.1.1 s) := Nat.card_sigma
    _ ≤ ∑ _ : ExponentTwoLayerChild R k, B := Finset.sum_le_sum fun M _ => htail M
    _ = Nat.card (ExponentTwoLayerChild R k) * B := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ hfirst

end Erdos1160

/-- info: 'Erdos1160.card_exponentTwoProfileKernels_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_exponentTwoProfileKernels_le
