module

public import Erdos1160.HigmanGaussianCard
public import Erdos1160.HigmanInvariantSubspace

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
  [Fact (Nat.Prime 2)] [Module.Finite (ZMod 2) V] [Finite V]

/-- Bound one intersection fibre by subspaces of a vector space of dimension
equal to the nullity of the endomorphism. -/
theorem card_invariantSubspaceFibre_le (T : V →ₗ[ZMod 2] V) (m : ℕ)
    (W : Submodule (ZMod 2) V) (hWI : W ≤ T.range) :
    Nat.card (InvariantSubspaceFibre T m W) ≤
      gaussCard (Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) T.range)
        (m - Module.finrank (ZMod 2) W) := by
  classical
  by_cases h : Nonempty (InvariantSubspaceFibre T m W)
  · let hW := invariantSubspaceFibre_le_comap h.some
    let F := W.mapQ W T hW
    let : Finite (V ⧸ W) := Finite.of_surjective W.mkQ W.mkQ_surjective
    let : Finite (Submodule (ZMod 2) F.ker) :=
      Finite.of_injective (fun S : Submodule (ZMod 2) F.ker => (S : Set F.ker))
        SetLike.coe_injective
    let e := invariantSubspaceFibreEmbedding T m W hW
    calc
      _ ≤ Nat.card (DimSubspace F.ker (m - Module.finrank (ZMod 2) W)) :=
        Nat.card_le_card_of_injective e e.injective
      _ = _ := by
        rw [card_dimSubspace_eq_gaussCard, finrank_ker_mapQ_self T W hWI hW]
  · let : IsEmpty (InvariantSubspaceFibre T m W) := not_nonempty_iff.mp h
    simp only [Nat.card_of_isEmpty, Nat.zero_le]

/-- The Gaussian convolution bounding the invariant subspaces of dimension `m`. -/
theorem card_invariantSubspace_le_gauss_sum (T : V →ₗ[ZMod 2] V) (m : ℕ) :
    Nat.card (InvariantSubspace T m) ≤
      ∑ w : Fin (m + 1), gaussCard (Module.finrank (ZMod 2) T.range) w *
        gaussCard (Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) T.range)
          (m - w) := by
  classical
  let I := T.range
  let X := {W : Submodule (ZMod 2) I // Module.finrank (ZMod 2) W ≤ m}
  let B (W : X) := InvariantSubspaceFibre T m (W.val.map I.subtype)
  let : Finite (Submodule (ZMod 2) V) :=
    Finite.of_injective (fun S : Submodule (ZMod 2) V => (S : Set V))
      SetLike.coe_injective
  let : ∀ W : X, Finite (B W) := fun W => by
    dsimp only [B, InvariantSubspaceFibre, InvariantSubspace]
    infer_instance
  have hm (N : InvariantSubspace T m) :
      (N.val.comap I.subtype).map I.subtype = N.val ⊓ T.range := by
    rw [Submodule.map_comap_subtype, inf_comm]
  have hd (N : InvariantSubspace T m) :
      Module.finrank (ZMod 2) (N.val.comap I.subtype) ≤ m := by
    rw [← Submodule.finrank_map_subtype_eq I, hm N]
    exact (Submodule.finrank_mono inf_le_left).trans_eq N.property.1
  let e (N : InvariantSubspace T m) : Σ W : X, B W :=
    ⟨⟨N.val.comap I.subtype, hd N⟩, ⟨N, (hm N).symm⟩⟩
  have he : Function.Injective e := fun _ _ h => congrArg (fun p : Σ W : X, B W => p.2.val) h
  let : Finite (Submodule (ZMod 2) I) :=
    Finite.of_injective (fun S : Submodule (ZMod 2) I => (S : Set I))
      SetLike.coe_injective
  refine (Nat.card_le_card_of_injective e he).trans ?_
  apply card_sigma_smallSubspace_le_gauss_sum m _ B
  intro W
  have hwi : W.val.map I.subtype ≤ T.range := Submodule.map_subtype_le I W.val
  have hf := card_invariantSubspaceFibre_le T m (W.val.map I.subtype) hwi
  rwa [Submodule.finrank_map_subtype_eq] at hf

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_invariantSubspaceFibre_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_invariantSubspaceFibre_le

/-- info: 'Erdos1160.Higman.card_invariantSubspace_le_gauss_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_invariantSubspace_le_gauss_sum
