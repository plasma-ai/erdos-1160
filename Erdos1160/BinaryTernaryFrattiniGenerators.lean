module

public import Erdos1160.BinaryTernaryInverterBounds
public import Erdos1160.FrattiniLinearOrbitLifts
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Generators from the fixed and moving binary spaces

A basis of the fixed space and one or two seeds in the moving space span
all quotient coordinates under the order-three action. Lift that spanning
family to obtain fixed generators and generating orbits in the group.
-/

@[expose] public section

namespace Erdos1160

/-- A moving space of dimension two or four gives one or two lift seeds,
together with one fixed lift per vector in a basis of the fixed space. -/
theorem exists_binary_ternary_frattini_generators {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (hG : IsPGroup 2 G) (a : MulAut G) (ha : orderOf a = 3)
    (e : G ⧸ frattini G ≃* Multiplicative V)
    {k : ℕ} (hk : k = 1 ∨ k = 2)
    (hm : Module.finrank (ZMod 2) (ternaryMoving
      (binaryMulAutLinearEquiv V (MulAut.congr e (frattiniQuotientMulAut G a)))) = 2 * k) :
    let α := binaryMulAutLinearEquiv V (MulAut.congr e (frattiniQuotientMulAut G a))
    ∃ (f : Fin (Module.finrank (ZMod 2) (ternaryFixed α)) → G) (u : Fin k → G),
      (∀ i, a (f i) = f i) ∧ Subgroup.closure (Set.range f ∪ Set.range
        (fun i : Fin 3 × Fin k => (a ^ (i.1 : ℕ)) (u i.2))) = ⊤ := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let β := frattiniQuotientMulAut G a
  let α := binaryMulAutLinearEquiv V (MulAut.congr e β)
  have hβ3 : β ^ 3 = 1 := by
    change frattiniQuotientMulAut G a ^ 3 = 1
    rw [← map_pow, ← ha, pow_orderOf_eq_one, map_one]
  have hα3 : α ^ 3 = 1 := by
    dsimp only [α]
    rw [← map_pow, ← map_pow, hβ3, map_one, map_one]
  let F := ternaryFixed α
  let M := ternaryMoving α
  let ρ := ternaryMovingRotation α hα3
  let : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  let : Module.Finite (ZMod 2) M := Module.Finite.of_finite
  let b := Module.finBasis (ZMod 2) F
  obtain ⟨s, hs⟩ := exists_binary_ternary_orbit_seeds_span ρ
    (ternaryMovingRotation_cube α hα3) (ternaryMovingRotation_free α hα3) hk hm
  let v (i : Fin (Module.finrank (ZMod 2) F)) : V := b i
  let w (i : Fin k) : V := s i
  have hv (i : Fin (Module.finrank (ZMod 2) F)) : α (v i) = v i :=
    (mem_ternaryFixed_iff α (v i)).mp (b i).property
  have hvSpan : Submodule.span (ZMod 2) (Set.range v) = F := by
    have hvRange : Set.range v = F.subtype '' Set.range b := by
      change Set.range (F.subtype ∘ b) = F.subtype '' Set.range b
      rw [Set.range_comp]
    rw [hvRange, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hp (n : ℕ) (x : M) : ((ρ ^ n) x : V) = (α ^ n) (x : V) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ' ρ, pow_succ' α, LinearEquiv.mul_apply, LinearEquiv.mul_apply]
      exact (coe_ternaryMovingRotation_apply α hα3 ((ρ ^ n) x)).trans (congrArg α (ih x))
  have hwSpan : Submodule.span (ZMod 2) (Set.range
      (fun i : Fin k × ℕ => (α ^ i.2) (w i.1))) = M := by
    have hwRange : Set.range (fun i : Fin k × ℕ => (α ^ i.2) (w i.1)) = M.subtype ''
        Set.range (fun i : Fin k × ℕ => (ρ ^ i.2) (s i.1)) := by
      rw [← Set.range_comp]
      exact congrArg Set.range (funext fun i => (hp i.2 (s i.1)).symm)
    rw [hwRange, Submodule.span_image, hs, Submodule.map_top, Submodule.range_subtype]
  have hspan : Submodule.span (ZMod 2) (Set.range v ∪ Set.range
      (fun i : Fin k × ℕ => (α ^ i.2) (w i.1))) = ⊤ := by
    rw [Submodule.span_union, hvSpan, hwSpan]
    exact (ternaryFixed_isCompl_moving α hα3).sup_eq_top
  have hcoord (x : G ⧸ frattini G) : e (β x) = Multiplicative.ofAdd (α (e x).toAdd) := by
    change e (β x) = e (β (e.symm (e x)))
    rw [e.symm_apply_apply]
  obtain ⟨f, u, _, hf, _, hgen⟩ := exists_frattini_linear_orbit_generating_lifts
    hG a ha e α hcoord v w hv hspan
  exact ⟨f, u, hf, hgen⟩

end Erdos1160

/-- info: 'Erdos1160.exists_binary_ternary_frattini_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_binary_ternary_frattini_generators
