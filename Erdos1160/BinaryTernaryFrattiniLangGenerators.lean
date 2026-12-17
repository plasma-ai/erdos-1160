module

public import Erdos1160.FrattiniLangOrbitCount
public import Erdos1160.BinaryTernaryFrattiniGenerators
public import Erdos1160.BinaryTernaryOrbitBasis
public import Erdos1160.FrattiniLinearOrbitLifts
import all Erdos1160.BinaryTernaryInverterSplit
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Frattini generators from fixed lifts and Lang displacements

A fixed-space basis and half as many seeds as moving dimensions span
the binary quotient under the order-three action. Each moving seed is
a Lang displacement, so the generating orbits lift through the Lang map.
-/

@[expose] public section

namespace Erdos1160

/-- In moving dimension `2 * k`, the Lang displacements of `k` lift seeds
have generating orbits together with the fixed lifts. -/
theorem exists_binary_ternary_frattini_lang_generators_of_moving_finrank {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (hG : IsPGroup 2 G) (a : MulAut G) (ha : orderOf a = 3)
    (e : G ⧸ frattini G ≃* Multiplicative V)
    {k : ℕ}
    (hm : Module.finrank (ZMod 2) (ternaryMoving
      (binaryMulAutLinearEquiv V (MulAut.congr e (frattiniQuotientMulAut G a)))) = 2 * k) :
    let α := binaryMulAutLinearEquiv V (MulAut.congr e (frattiniQuotientMulAut G a))
    ∃ (f : Fin (Module.finrank (ZMod 2) (ternaryFixed α)) → G) (u : Fin k → G),
      (∀ i, a (f i) = f i) ∧ Subgroup.closure (Set.range f ∪ Set.range
        (fun i : Fin 3 × Fin k => (a ^ (i.1 : ℕ)) (automorphismDisplacement a (u i.2)))) = ⊤ := by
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
  obtain ⟨s, hs⟩ := exists_binary_ternary_orbit_seeds_span_of_finrank ρ
    (ternaryMovingRotation_cube α hα3) (ternaryMovingRotation_free α hα3) hm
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
  obtain ⟨f, u, _, hf, hu, hgen⟩ := exists_frattini_linear_orbit_generating_lifts
    hG a ha e α hcoord v w hv hspan
  let p := QuotientGroup.mk' (frattini G)
  have hdisp (i : Fin k) : -(α (w i)) + α (α (w i)) = w i := by
    have htr : w i + α (w i) + α (α (w i)) = 0 := (s i).property
    have hneg (x : V) : -x = x := neg_eq_of_add_eq_zero_left (binary_add_self x)
    rw [hneg]
    apply add_left_cancel (a := w i)
    rw [← add_assoc, htr, binary_add_self]
  have hlift (i : Fin k) : ∃ x : G, p (automorphismDisplacement a x) = p (u i) := by
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (frattini G)
      (e.symm (Multiplicative.ofAdd (α (w i))))
    have he : e (p x) = Multiplicative.ofAdd (α (w i)) := by
      change e (QuotientGroup.mk' (frattini G) x) = _
      rw [hx, e.apply_symm_apply]
    refine ⟨x, e.injective ?_⟩
    rw [show p (automorphismDisplacement a x) =
      automorphismDisplacement β (p x) from frattini_mk_automorphismDisplacement a x]
    rw [automorphismDisplacement, map_mul, map_inv, hcoord, he, hu]
    exact congrArg Multiplicative.ofAdd (hdisp i)
  choose x hx using hlift
  let y (j : Fin 3 × Fin k) := (a ^ (j.1 : ℕ)) (automorphismDisplacement a (x j.2))
  let t (j : Fin 3 × Fin k) := (a ^ (j.1 : ℕ)) (u j.2)
  have he : p ∘ y = p ∘ t := by
    funext j
    change QuotientGroup.mk ((a ^ (j.1 : ℕ)) (automorphismDisplacement a (x j.2))) =
      QuotientGroup.mk ((a ^ (j.1 : ℕ)) (u j.2))
    rw [← frattiniQuotientMulAut_apply_mk, ← frattiniQuotientMulAut_apply_mk]
    exact congrArg (frattiniQuotientMulAut G (a ^ (j.1 : ℕ))) (hx j.2)
  have hsets : p '' (Set.range f ∪ Set.range y) = p '' (Set.range f ∪ Set.range t) := by
    rw [Set.image_union, Set.image_union, ← Set.range_comp p y, ← Set.range_comp p t, he]
  refine ⟨f, x, hf, ?_⟩
  change Subgroup.closure (Set.range f ∪ Set.range y) = ⊤
  have hmap : (Subgroup.closure (Set.range f ∪ Set.range y)).map p = ⊤ := by
    rw [MonoidHom.map_closure, hsets, ← MonoidHom.map_closure,
      show Subgroup.closure (Set.range f ∪ Set.range t) = ⊤ from hgen,
      Subgroup.map_top_of_surjective p (QuotientGroup.mk'_surjective _)]
  apply frattini_nongenerating
  rw [sup_comm, ← QuotientGroup.comap_map_mk', hmap, Subgroup.comap_top]

/-- A moving space of dimension two or four gives one or two lift seeds,
whose Lang displacements have generating orbits together with the fixed lifts. -/
theorem exists_binary_ternary_frattini_lang_generators {G V : Type*}
    [Group G] [Finite G] [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (hG : IsPGroup 2 G) (a : MulAut G) (ha : orderOf a = 3)
    (e : G ⧸ frattini G ≃* Multiplicative V)
    {k : ℕ} (hk : k = 1 ∨ k = 2)
    (hm : Module.finrank (ZMod 2) (ternaryMoving
      (binaryMulAutLinearEquiv V (MulAut.congr e (frattiniQuotientMulAut G a)))) = 2 * k) :
    let α := binaryMulAutLinearEquiv V (MulAut.congr e (frattiniQuotientMulAut G a))
    ∃ (f : Fin (Module.finrank (ZMod 2) (ternaryFixed α)) → G) (u : Fin k → G),
      (∀ i, a (f i) = f i) ∧ Subgroup.closure (Set.range f ∪ Set.range
        (fun i : Fin 3 × Fin k => (a ^ (i.1 : ℕ)) (automorphismDisplacement a (u i.2)))) = ⊤ := by
  rcases hk with rfl | rfl <;> exact exists_binary_ternary_frattini_lang_generators_of_moving_finrank hG a ha e hm

end Erdos1160

/-- info: 'Erdos1160.exists_binary_ternary_frattini_lang_generators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_binary_ternary_frattini_lang_generators

/-- info: 'Erdos1160.exists_binary_ternary_frattini_lang_generators_of_moving_finrank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_binary_ternary_frattini_lang_generators_of_moving_finrank
