module

public import Erdos1160.SolvableChiefFactorRecurrence
import Erdos1160.ElementaryIrreducibleExtensionCount
import all Erdos1160.Order1296ExtensionBounds
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

namespace Erdos1160

/-- An irreducible binary representation of dimension at least two cannot
have a binary group as its image. -/
theorem not_irreducible_elementary_binary_of_image_two {r : ℕ} (hr : 2 ≤ r)
    {Q : Type} [Group Q] (φ : Q →* MulAut (ElementaryAbelianCoordinates 2 r))
    (hφ : IsPGroup 2 φ.range) : ¬ (elementaryCoordinateRepresentation 2 r φ).IsIrreducible := by
  classical
  intro hi
  let N := ElementaryAbelianCoordinates 2 r
  let ρ := elementaryCoordinateRepresentation 2 r φ
  have hd : 2 ∣ Nat.card N := (card_coordinate_group 2 r) ▸ dvd_pow_self _ (by omega : r ≠ 0)
  obtain ⟨z, hz, hne⟩ := hφ.exists_fixed_point_of_prime_dvd_card_of_fixed_point N hd
    (a := (1 : N)) (MulAction.mem_fixedPoints.mpr (fun a : φ.range => a.val.map_one))
  let v := Multiplicative.toAdd z
  have hv : v ≠ 0 := fun h => hne (Multiplicative.toAdd.injective h).symm
  have hfix (g : Q) : ρ g v = v := by
    rw [show ρ = elementaryCoordinateRepresentation 2 r φ from rfl,
      elementaryCoordinateRepresentation_apply]
    exact congrArg Multiplicative.toAdd (MulAction.mem_fixedPoints.mp hz (φ.rangeRestrict g))
  let W : Subrepresentation ρ :=
    { toSubmodule := Submodule.span (ZMod 2) {v}
      apply_mem_toSubmodule := by
        intro g w h
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp h
        rw [map_smul, hfix]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v)) }
  have hdim : Module.finrank (ZMod 2) W.toSubmodule = 1 := finrank_span_singleton hv
  rcases hi.eq_bot_or_eq_top W with h | h
  · rw [h] at hdim
    change Module.finrank (ZMod 2) (⊥ : Submodule (ZMod 2) (Fin r → ZMod 2)) = 1 at hdim
    simp only [finrank_bot] at hdim; omega
  · rw [h] at hdim
    change Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin r → ZMod 2)) = 1 at hdim
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
    omega

/-- The group order and the general linear group order jointly constrain the
image of an elementary binary action. -/
theorem not_irreducible_binary_of_gcd_dvd_two_pow {r k : ℕ} (hr : 2 ≤ r)
    {Q : Type} [Group Q] [Finite Q] (φ : Q →* MulAut (ElementaryAbelianCoordinates 2 r))
    (hg : Nat.gcd (Nat.card Q) (∏ j : Fin r, (2 ^ r - 2 ^ j.val)) ∣ 2 ^ k) :
    ¬ (elementaryCoordinateRepresentation 2 r φ).IsIrreducible := by
  apply not_irreducible_elementary_binary_of_image_two hr
  have hd := Nat.dvd_gcd (Subgroup.card_range_dvd φ) φ.range.card_subgroup_dvd_card
  rw [card_coordinate_automorphisms] at hd
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hd.trans hg)
  exact IsPGroup.of_card hj

end Erdos1160
