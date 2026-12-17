module

public import Erdos1160.ExponentTwoLayerProfile
public import Erdos1160.RankKernelCount

@[expose] public section

open Subgroup

namespace Erdos1160

/-- Count 2-group isomorphism classes with a fixed rank and third-layer order
by splitting the relation-kernel count at its first layer. -/
theorem rank_two_group_classes_profile_le (d k s : ℕ) :
    gWith (fun G => Group.rank G = d ∧
      Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2 ^ s)
      (2 ^ (d + k + s)) ≤
    (4 * 2 ^ (k * ((d + 1).choose 2 - k))) *
      (4 ^ s * 2 ^ (((d + 1).choose 2 + d * k) * s + d * (s ^ 2 - s) / 2)) := by
  let F := FreeGroup (Fin d)
  let R := exponentTwoLayer (⊤ : Subgroup F)
  let x : Fin d → F := FreeGroup.of
  have hx : closure (Set.range x) = ⊤ := FreeGroup.closure_range_of (Fin d)
  have hR : R.index = 2 ^ d := exponentTwoLayer_freeGroup_index d
  let _ : Finite (RankLayerKernels d k s) := finite_exponentTwoProfileKernels R hR k s
  have hmu : Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) ≤ (d + 1).choose 2 := by
    simpa only [Nat.card_fin] using exponentTwoLayerInitial_finrank_le x hx
  exact (rank_two_group_classes_layer_le_relation_kernels d k s).trans (by
    simpa only [Nat.card_fin] using card_exponentTwoProfileKernels_le x hx R hR le_rfl _ hmu k s)

end Erdos1160

/-- info: 'Erdos1160.rank_two_group_classes_profile_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_two_group_classes_profile_le
