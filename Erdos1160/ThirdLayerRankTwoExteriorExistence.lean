module

public import Erdos1160.ThirdLayerTwoVisibleSquares
public import Erdos1160.ThirdLayerTwoScalarAnnihilator

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# An exterior column for a four-output mixed commutator pairing
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

/-- A mixed pairing with four independent scalar projections cannot be
supported on the two active lower coordinates of a diagonal scalar action. -/
theorem exists_nonzero_pairing_on_visible_kernel
    {U W : Type*} [AddCommGroup U] [Module 𝔽₂ U] [Finite U] [AddCommGroup W] [Module 𝔽₂ W]
    (π : W →ₗ[𝔽₂] 𝔽₂ × 𝔽₂) (hπ : Function.Surjective π)
    (q : (𝔽₂ × 𝔽₂) × U → W)
    (β : ((𝔽₂ × 𝔽₂) × U) →ₗ[𝔽₂] ((𝔽₂ × 𝔽₂) × U) →ₗ[𝔽₂] W)
    (hquad : ∀ v u, q (v + u) = q v + q u + β v u)
    (hqspan : Submodule.span 𝔽₂ (Set.range q) = ⊤)
    (C : ((𝔽₂ × 𝔽₂) × U) →ₗ[𝔽₂] W →ₗ[𝔽₂] (Fin 4 → 𝔽₂))
    (hCspan : Submodule.span 𝔽₂ (Set.range fun p : ((𝔽₂ × 𝔽₂) × U) × W => C p.1 p.2) = ⊤)
    (hdiag : ∀ v, C v (q v) = 0)
    (hfirst : ∀ v, v.1.1 * (π (q v)).1 + v.1.2 * (π (q v)).2 = 0) :
    ∃ v w, π w = 0 ∧ C v w ≠ 0 := by
  let V := (𝔽₂ × 𝔽₂) × U
  let Z := Fin 4 → 𝔽₂
  let p₀ := (LinearMap.fst 𝔽₂ 𝔽₂ 𝔽₂).comp π
  let p₁ := (LinearMap.snd 𝔽₂ 𝔽₂ 𝔽₂).comp π
  let q₀ (v : V) := p₀ (q v)
  let q₁ (v : V) := p₁ (q v)
  have hquad₀ (v u : V) : q₀ (v + u) = q₀ v + q₀ u + (β.compr₂ p₀) v u := by
    simp only [q₀, hquad, map_add, LinearMap.compr₂_apply]
  have hquad₁ (v u : V) : q₁ (v + u) = q₁ v + q₁ u + (β.compr₂ p₁) v u := by
    simp only [q₁, hquad, map_add, LinearMap.compr₂_apply]
  obtain ⟨l₀, l₁, m, c, e, f, hq⟩ := diagonalTwo_visible_square_values q₀ q₁
    (β.compr₂ p₀) (β.compr₂ p₁) hquad₀ hquad₁ hfirst
  have hqproj : Submodule.span 𝔽₂ (Set.range fun v : V => (q₀ v, q₁ v)) = ⊤ := by
    change Submodule.span 𝔽₂ (Set.range (π ∘ q)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, hqspan, Submodule.map_top, LinearMap.range_eq_top.mpr hπ]
  have hcap := card_twoVisibleSquareAnnihilator_le_eight q₀ q₁ l₀ l₁ m c e f hq hqproj
  by_contra! h
  obtain ⟨w₀, hw₀⟩ := hπ (1, 0)
  obtain ⟨w₁, hw₁⟩ := hπ (0, 1)
  have hlin (v : V) (w : W) :
      C v w = (π w).1 • C v w₀ + (π w).2 • C v w₁ := by
    let w' := (π w).1 • w₀ + (π w).2 • w₁
    have hw' : π w' = π w := by
      rcases hπw : π w with ⟨a, b⟩
      simp [w', hπw, hw₀, hw₁, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    have hc := h v (w - w') (by rw [map_sub, hw', sub_self])
    rw [map_sub, sub_eq_zero] at hc
    rw [hc]
    simp only [w', map_add, map_smul]
  let L := Z →ₗ[𝔽₂] 𝔽₂
  let A := twoVisibleSquareAnnihilator q₀ q₁
  let : Finite (V →ₗ[𝔽₂] 𝔽₂) :=
    Finite.of_injective (fun x : V →ₗ[𝔽₂] 𝔽₂ => (x : V → 𝔽₂)) DFunLike.coe_injective
  let : Finite A := inferInstanceAs (Finite (twoVisibleSquareAnnihilator q₀ q₁))
  let code (l : L) : A := ⟨(l.comp (C.flip w₀), l.comp (C.flip w₁)), by
    change ∀ v : V, l (C v w₀) * q₀ v + l (C v w₁) * q₁ v = 0
    intro v
    have he := congrArg l (hdiag v)
    rw [hlin, map_add, map_smul, map_smul, map_zero] at he
    simpa only [q₀, q₁, p₀, p₁, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply,
      smul_eq_mul, mul_comm] using he⟩
  have hinj : Function.Injective code := by
    intro l l' he
    have h₀ := congrArg (fun a : A => a.val.1) he
    have h₁ := congrArg (fun a : A => a.val.2) he
    have hv₀ (v : V) : l (C v w₀) = l' (C v w₀) := LinearMap.congr_fun h₀ v
    have hv₁ (v : V) : l (C v w₁) = l' (C v w₁) := LinearMap.congr_fun h₁ v
    have hker : Submodule.span 𝔽₂ (Set.range fun p : V × W => C p.1 p.2) ≤ (l - l').ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨⟨v, w⟩, rfl⟩
      change C v w ∈ (l - l').ker
      rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, hlin]
      simp only [map_add, map_smul, hv₀, hv₁]
    rw [hCspan] at hker
    exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique hker))
  have hcard : Nat.card L = 16 := by
    change Nat.card (Module.Dual 𝔽₂ Z) = 16
    rw [Module.natCard_eq_pow_finrank (K := 𝔽₂), Subspace.dual_finrank_eq, Nat.card_zmod]
    simp [Z]
  have hle := (Nat.card_le_card_of_injective code hinj).trans hcap
  rw [hcard] at hle
  omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_nonzero_pairing_on_visible_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_nonzero_pairing_on_visible_kernel
