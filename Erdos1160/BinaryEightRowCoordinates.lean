module

public import Erdos1160.BinarySurjectionRangeCoordinates

/-!
# Upper coordinates for binary functionals with two fixed heads
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

/-- Keep the first two coordinates and place each pair of functionals in two further coordinates. -/
theorem exists_binaryRowCoordinates_preserving_first_two
    {V : Type*} [AddCommGroup V] [Module 𝔽₂ V] [FiniteDimensional 𝔽₂ V] {d t : ℕ}
    (hd : 2 ≤ d) (v₀ : V ≃ₗ[𝔽₂] (Fin d → 𝔽₂)) (f : Fin t → Fin 2 → (V →ₗ[𝔽₂] 𝔽₂)) :
    ∃ v : V ≃ₗ[𝔽₂] (Fin d → 𝔽₂),
      (∀ x (j : Fin 2), v x (Fin.castLE hd j) = v₀ x (Fin.castLE hd j)) ∧
      ∀ (l : Fin t) (j : Fin 2) (i : Fin d), min ((t + 1) * 2) d ≤ i.val → f l j (v.symm (Pi.single i 1)) = 0 := by
  let U := (Fin (t + 1) × Fin 2) → 𝔽₂
  let head (j : Fin 2) : V →ₗ[𝔽₂] 𝔽₂ :=
    (LinearMap.proj (Fin.castLE hd j)).comp v₀.toLinearMap
  let A : Fin (t + 1) → Fin 2 → (V →ₗ[𝔽₂] 𝔽₂) := Fin.cases head f
  let F : V →ₗ[𝔽₂] U := LinearMap.pi fun t => A t.1 t.2
  let p : U →ₗ[𝔽₂] (Fin 2 → 𝔽₂) := LinearMap.pi fun j => LinearMap.proj (0, j)
  have hhead (x : V) (j : Fin 2) : p (F x) j = v₀ x (Fin.castLE hd j) := rfl
  have hp : Function.Surjective (p.comp F) := by
    intro y
    let z (i : Fin d) : 𝔽₂ := if hi : i.val < 2 then y ⟨i.val, hi⟩ else 0
    refine ⟨v₀.symm z, ?_⟩
    funext j
    change p (F (v₀.symm z)) j = y j
    rw [hhead, LinearEquiv.apply_symm_apply]
    change (if hj : j.val < 2 then y ⟨j.val, hj⟩ else 0) = y j
    rw [dite_eq_left j.isLt]
  have hdim : Module.finrank 𝔽₂ V = d := v₀.finrank_eq.trans (Module.finrank_fin_fun (R := 𝔽₂))
  obtain ⟨s, hrs, hsd, v, hs, hv, htail⟩ :=
    exists_binary_coordinates_preserving_composed_surjection hdim F p hp
  have hrows : s ≤ (t + 1) * 2 := by
    rw [hs]
    apply (Submodule.finrank_le F.range).trans_eq
    change Module.finrank 𝔽₂ ((Fin (t + 1) × Fin 2) → 𝔽₂) = (t + 1) * 2
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  refine ⟨v, ?_, ?_⟩
  · intro x j
    exact (hv x j).symm.trans (hhead x j)
  · intro l j i hi
    have h := congrFun (htail i ((le_min hrows hsd).trans hi)) (l.succ, j)
    change f l j (v.symm (Pi.single i 1)) = 0 at h
    exact h

/-- Keep the first two coordinates and place six more linear functionals
in the span of the first eight coordinates. -/
theorem exists_binaryEightRowCoordinates_preserving_first_two
    {V : Type*} [AddCommGroup V] [Module 𝔽₂ V] [FiniteDimensional 𝔽₂ V] {d : ℕ}
    (hd : 2 ≤ d) (v₀ : V ≃ₗ[𝔽₂] (Fin d → 𝔽₂)) (f : Fin 3 → Fin 2 → (V →ₗ[𝔽₂] 𝔽₂)) :
    ∃ v : V ≃ₗ[𝔽₂] (Fin d → 𝔽₂),
      (∀ x (j : Fin 2), v x (Fin.castLE hd j) = v₀ x (Fin.castLE hd j)) ∧
      ∀ (l : Fin 3) (j : Fin 2) (i : Fin d), min 8 d ≤ i.val → f l j (v.symm (Pi.single i 1)) = 0 := by
  exact exists_binaryRowCoordinates_preserving_first_two hd v₀ f

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_binaryEightRowCoordinates_preserving_first_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_binaryEightRowCoordinates_preserving_first_two
