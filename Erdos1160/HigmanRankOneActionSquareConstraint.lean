module

public import Erdos1160.HigmanGroup
public import Mathlib.LinearAlgebra.Span.Basic

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {V W : Type*}
  [AddCommGroup V] [Module (ZMod 2) V]
  [AddCommGroup W] [Module (ZMod 2) W]

/-- For a rank-one action, a scalar square functional killing all polar
values is distinct from the action's lower functional. -/
theorem rankOneAction_squareFunctional_ne
    (a : V →ₗ[ZMod 2] ZMod 2) (b τ s : W →ₗ[ZMod 2] ZMod 2)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (q : V → W) (β : V →ₗ[ZMod 2] V →ₗ[ZMod 2] W)
    (hsym : ∀ x y, β x y = β y x)
    (hspan : Submodule.span (ZMod 2) (Set.range q ∪ Set.range (fun p : V × V => β p.1 p.2)) = ⊤)
    (hτ : ∀ x y, τ (β x y) = 0)
    (hdiag : ∀ x, a x * b (q x) = 0)
    (hsquare : ∀ x y, a y * b (q x) = a x * b (β x y) + s (β x y)) :
    τ ≠ b := by
  intro he
  have hbβ (x y : V) : b (β x y) = 0 := he ▸ hτ x y
  have haone : ∃ y, a y = 1 := by
    by_contra h
    apply ha
    apply LinearMap.ext
    intro y
    exact (zmod_two_cases (a y)).resolve_right fun hy => h ⟨y, hy⟩
  obtain ⟨y, hy⟩ := haone
  have hbqy : b (q y) = 0 := by
    simpa only [hy, one_mul] using hdiag y
  have hbq (x : V) : b (q x) = 0 := by
    calc
      _ = a y * b (q x) := by rw [hy, one_mul]
      _ = s (β x y) := by simpa only [hbβ, mul_zero, zero_add] using hsquare x y
      _ = s (β y x) := congrArg s (hsym x y)
      _ = a x * b (q y) := by simpa only [hbβ, mul_zero, zero_add] using (hsquare y x).symm
      _ = 0 := by rw [hbqy, mul_zero]
  apply hb
  apply LinearMap.ker_eq_top.mp
  apply top_unique
  rw [← hspan]
  apply Submodule.span_le.mpr
  rintro _ (⟨v, rfl⟩ | ⟨⟨v, u⟩, rfl⟩)
  · exact LinearMap.mem_ker.mpr (hbq v)
  · exact LinearMap.mem_ker.mpr (hbβ v u)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.rankOneAction_squareFunctional_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.rankOneAction_squareFunctional_ne
