module

public import Erdos1160.HigmanGaussianExact
public import Erdos1160.HigmanKernelOrbitCover

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private abbrev Coord := Idx 3 → ZMod 2
private abbrev Coeff := Idx 3 → Fin 3 → ZMod 2

private theorem finrank_kernel_three_three {b : Coeff} (hb : Spans b) :
    Module.finrank (ZMod 2) (coefficientLinearMap b).ker = 3 := by
  have hs := (coefficientLinearMap_surjective_iff b).mpr hb
  have h := (coefficientLinearMap b).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_fintype_fun_eq_card,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin, card_idx] at h
  omega

private theorem card_three_kernel_spaces : Nat.card (DimSubspace Coord 3) = 1395 := by
  rw [card_dimSubspace_eq_gaussCard, Module.finrank_fintype_fun_eq_card, card_idx]
  change gaussCard 6 3 = 1395
  rw [gaussCard_three_eq (by decide : 3 ≤ 6)]
  decide +kernel

private noncomputable def quotientCoordinates (N : DimSubspace Coord 3) :
    (Coord ⧸ N.val) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) := by
  apply LinearEquiv.ofFinrankEq
  have h := N.val.finrank_quotient_add_finrank
  rw [N.property, Module.finrank_fintype_fun_eq_card, card_idx] at h
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  omega

open Classical in
/-- An injective table of 1395 mapped kernels exhausts all possible kernels
of spanning families with dimensions `(3,3)`. -/
theorem spanning_classes_three_three_card_le_of_injective_kernel_table {n : ℕ}
    (r : Fin n → DimSubspace (Idx 3 → ZMod 2) 3)
    (rep : Fin 1395 → Fin n) (A : Fin 1395 → AddAut (Fin 3 → ZMod 2))
    (hinj : Function.Injective fun i =>
      (r (rep i)).val.map (quadraticCoordinateEquiv (A i)).toLinearMap) :
    ((spanning 3 3).image (hclass 3 3)).card ≤ n := by
  let f (i : Fin 1395) : DimSubspace Coord 3 :=
    ⟨_, ((quadraticCoordinateEquiv (A i)).finrank_map_eq _).trans (r (rep i)).property⟩
  let : Finite (Submodule (ZMod 2) Coord) := Finite.of_injective
    (fun N : Submodule (ZMod 2) Coord => (N : Set Coord)) SetLike.coe_injective
  have hf : Function.Injective f := fun _ _ h => hinj (congrArg Subtype.val h)
  have hs : Function.Surjective f := (hf.bijective_of_nat_card_le (by
    rw [card_three_kernel_spaces, Nat.card_fin])).2
  let s (j : Fin n) :=
    (surjectionsWithKernelEquiv (r j).val).symm (quotientCoordinates (r j))
  let b (j : Fin n) : Coeff := fun p => (s j).val (Pi.single p 1)
  have hmap (j : Fin n) : coefficientLinearMap (b j) = (s j).val :=
    coefficientLinearMap_of_single _
  have hspan (j : Fin n) : Spans (b j) := by
    rw [← coefficientLinearMap_surjective_iff, hmap]
    exact (s j).property.1
  apply spanning_classes_card_le_of_kernel_cover b hspan
  intro c hc
  obtain ⟨i, hi⟩ := hs ⟨_, finrank_kernel_three_three hc⟩
  refine ⟨rep i, A i, ?_⟩
  rw [hmap, (s (rep i)).property.2]
  exact congrArg Subtype.val hi

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.spanning_classes_three_three_card_le_of_injective_kernel_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.spanning_classes_three_three_card_le_of_injective_kernel_table
