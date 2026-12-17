module

public import Erdos1160.BinarySurjectionCoordinates

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

/-- A surjective composite can be placed in the initial coordinates, with the
original map supported on as many coordinates as its range dimension. -/
theorem exists_binary_coordinates_preserving_composed_surjection
    {V U : Type*} [AddCommGroup V] [Module 𝔽₂ V] [FiniteDimensional 𝔽₂ V]
    [AddCommGroup U] [Module 𝔽₂ U] {d r : ℕ} (hd : Module.finrank 𝔽₂ V = d)
    (f : V →ₗ[𝔽₂] U) (g : U →ₗ[𝔽₂] (Fin r → 𝔽₂))
    (h : Function.Surjective (g.comp f)) :
    ∃ (s : ℕ) (hrs : r ≤ s) (hsd : s ≤ d) (v : V ≃ₗ[𝔽₂] (Fin d → 𝔽₂)),
      s = Module.finrank 𝔽₂ f.range ∧
      (∀ x i, g (f x) i = v x (Fin.castLE (hrs.trans hsd) i)) ∧
      ∀ j : Fin d, s ≤ j.val → f (v.symm (Pi.single j 1)) = 0 := by
  let s := Module.finrank 𝔽₂ f.range
  let A := g.domRestrict f.range
  have hA : Function.Surjective A := by
    intro y
    obtain ⟨x, hx⟩ := h y
    exact ⟨f.rangeRestrict x, hx⟩
  obtain ⟨hrs, e, h₀⟩ := exists_binary_coordinate_equiv_of_surjective (d := s) rfl A hA
  let C := e.toLinearMap.comp f.rangeRestrict
  have hC : Function.Surjective C := by
    intro y
    obtain ⟨u, hu⟩ := e.surjective y
    obtain ⟨x, hx⟩ := u.property
    exact ⟨x, (congrArg e (Subtype.ext hx)).trans hu⟩
  obtain ⟨hsd, v, hv⟩ := exists_binary_coordinate_equiv_of_surjective hd C hC
  refine ⟨s, hrs, hsd, v, rfl, ?_, ?_⟩
  · intro x i
    exact (h₀ (f.rangeRestrict x) i).trans (hv x (Fin.castLE hrs i))
  · intro j hj
    let x := v.symm (Pi.single j 1)
    have hc : C x = 0 := by
      funext t
      rw [hv x t]
      have hne : Fin.castLE hsd t ≠ j := by
        intro he
        have heq : t.val = j.val := congrArg Fin.val he
        omega
      rw [show v x = Pi.single j 1 from v.apply_symm_apply _, Pi.single_eq_of_ne hne]
      rfl
    have hzero : f.rangeRestrict x = 0 := e.injective (hc.trans e.map_zero.symm)
    exact congrArg Subtype.val hzero

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_binary_coordinates_preserving_composed_surjection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_binary_coordinates_preserving_composed_surjection
