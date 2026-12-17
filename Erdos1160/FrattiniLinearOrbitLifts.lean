module

public import Erdos1160.FrattiniOrbitGeneratorLifts
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Span.Defs

/-!
# Lifting binary spanning orbits from the Frattini quotient

The quotient has multiplicative coordinates in a binary vector space.
Spanning families in these coordinates generate the quotient as a group.
Powers of the order-three action reduce modulo three, so only three
lifts from each orbit are needed.
-/

@[expose] public section

namespace Erdos1160

/-- Lift a vector-space spanning family of fixed vectors and orbit seeds. -/
theorem exists_frattini_linear_orbit_generating_lifts {G V B I : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Module (ZMod 2) V]
    (hG : IsPGroup 2 G) (a : MulAut G) (ha : orderOf a = 3)
    (e : G ⧸ frattini G ≃* Multiplicative V) (α : V ≃ₗ[ZMod 2] V)
    (hcoord : ∀ x : G ⧸ frattini G, e (frattiniQuotientMulAut G a x) =
      Multiplicative.ofAdd (α (e x).toAdd))
    (v : B → V) (w : I → V) (hv : ∀ i, α (v i) = v i)
    (hspan : Submodule.span (ZMod 2) (Set.range v ∪ Set.range
      (fun i : I × ℕ => (α ^ i.2) (w i.1))) = ⊤) :
    ∃ (f : B → G) (u : I → G),
      (∀ i, e (QuotientGroup.mk' (frattini G) (f i)) = Multiplicative.ofAdd (v i)) ∧
      (∀ i, a (f i) = f i) ∧
      (∀ i, e (QuotientGroup.mk' (frattini G) (u i)) = Multiplicative.ofAdd (w i)) ∧
      Subgroup.closure (Set.range f ∪ Set.range
        (fun i : Fin 3 × I => (a ^ (i.1 : ℕ)) (u i.2))) = ⊤ := by
  let β := frattiniQuotientMulAut G a
  let f₀ (i : B) := e.symm (Multiplicative.ofAdd (v i))
  let u₀ (i : I) := e.symm (Multiplicative.ofAdd (w i))
  have hf₀ (i : B) : β (f₀ i) = f₀ i := by
    apply e.injective
    change e (frattiniQuotientMulAut G a (f₀ i)) = e (f₀ i)
    rw [hcoord, show e (f₀ i) = Multiplicative.ofAdd (v i) from e.apply_symm_apply _]
    exact congrArg Multiplicative.ofAdd (hv i)
  have hpow (n : ℕ) (x : G ⧸ frattini G) : e ((β ^ n) x) =
      Multiplicative.ofAdd ((α ^ n) (e x).toAdd) := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ' β, pow_succ' α]
      change e (frattiniQuotientMulAut G a ((β ^ n) x)) =
        Multiplicative.ofAdd (α ((α ^ n) (e x).toAdd))
      rw [hcoord, ih]
      rfl
  have hβ3 : β ^ 3 = 1 := by
    change frattiniQuotientMulAut G a ^ 3 = 1
    rw [← map_pow, ← ha, pow_orderOf_eq_one, map_one]
  have hmod (n : ℕ) : β ^ (n % 3) = β ^ n := by
    conv_rhs => rw [← Nat.mod_add_div n 3]
    rw [pow_add, pow_mul, hβ3, one_pow, mul_one]
  let H := Subgroup.closure (Set.range f₀ ∪ Set.range
    (fun i : Fin 3 × I => (β ^ (i.1 : ℕ)) (u₀ i.2)))
  let W : Submodule (ZMod 2) V := AddSubgroup.toZModSubmodule 2
    (Subgroup.toAddSubgroup' (H.map e.toMonoidHom))
  have hspan_le : Submodule.span (ZMod 2) (Set.range v ∪ Set.range
      (fun i : I × ℕ => (α ^ i.2) (w i.1))) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ (⟨i, rfl⟩ | ⟨⟨i, n⟩, rfl⟩)
    · change Multiplicative.ofAdd (v i) ∈ H.map e.toMonoidHom
      exact Subgroup.mem_map.mpr ⟨f₀ i, Subgroup.subset_closure (Or.inl ⟨i, rfl⟩), e.apply_symm_apply _⟩
    · change Multiplicative.ofAdd ((α ^ n) (w i)) ∈ H.map e.toMonoidHom
      let j : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by decide)⟩
      refine Subgroup.mem_map.mpr ⟨(β ^ (j : ℕ)) (u₀ i),
        Subgroup.subset_closure (Or.inr ⟨(j, i), rfl⟩), ?_⟩
      change e ((β ^ (n % 3)) (u₀ i)) = Multiplicative.ofAdd ((α ^ n) (w i))
      rw [hmod, hpow, show e (u₀ i) = Multiplicative.ofAdd (w i) from e.apply_symm_apply _]
      rfl
  have hgen : H = ⊤ := by
    have hW : W = ⊤ := top_unique (hspan ▸ hspan_le)
    apply top_unique
    intro x _
    have hx : (e x).toAdd ∈ W := hW ▸ Submodule.mem_top
    change e x ∈ H.map e.toMonoidHom at hx
    obtain ⟨y, hy, he⟩ := Subgroup.mem_map.mp hx
    exact e.injective he ▸ hy
  obtain ⟨f, u, hf, ha_f, hu, hgen'⟩ :=
    exists_frattini_orbit_generating_lifts hG a ha 3 f₀ u₀ hf₀ hgen
  refine ⟨f, u, fun i => ?_, ha_f, fun i => ?_, hgen'⟩
  · rw [hf]; exact e.apply_symm_apply _
  · rw [hu]; exact e.apply_symm_apply _

end Erdos1160

/--
info: 'Erdos1160.exists_frattini_linear_orbit_generating_lifts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_frattini_linear_orbit_generating_lifts
