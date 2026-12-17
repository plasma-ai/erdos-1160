module

public import Erdos1160.CentralTwoGeneratorColumns
public import Erdos1160.ExponentTwoLayerBranching
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Group

/-!
# Binary characters of the relation layer

A marked word section assigns a normalized factor set to each character.
The factor set determines the homomorphism on the free group because its
values on the marked generators are fixed.
-/

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Erdos1160

private theorem central_relation_layer_conjugation {G : Type*} [Group G]
    (R : Subgroup G) [R.Normal] (x : G) (r : R) :
    (QuotientGroup.mk' ((exponentTwoLayer R).subgroupOf R))
      ⟨x * (r : G) * x⁻¹, (inferInstance : R.Normal).conj_mem _ r.property x⟩ =
      (QuotientGroup.mk' ((exponentTwoLayer R).subgroupOf R)) r := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  change (((⟨x * (r : G) * x⁻¹, _⟩ : R) / r : R) : G) ∈ exponentTwoLayer R
  rw [Subgroup.coe_div, div_eq_mul_inv]
  apply mem_sup_left
  rw [commutator_comm]
  exact commutator_mem_commutator (mem_top x) r.property

private theorem deviation_associativity {G : Type*} [Group G]
    (a b c u v t : G) :
    a * b * u⁻¹ * (u * c * t⁻¹) =
      (a * (b * c * v⁻¹) * a⁻¹) * (a * v * t⁻¹) := by
  group

private theorem kernel_part_product {G : Type*} [Group G]
    (x y a b c : G) :
    x * y * c⁻¹ =
      (x * a⁻¹) * (a * (y * b⁻¹) * a⁻¹) * (a * b * c⁻¹) := by
  group

/-- A bound on the number of normalized binary cocycles bounds the dimension
of the marked presentation's relation layer. -/
theorem marked_relation_layer_finrank_le_of_cocycle_card {I Q : Type}
    [Finite I] [Group Q] [Finite Q] (w : CentralTwoGeneratorWords Q I)
    {m : ℕ} (hcard : Nat.card {c : Q → Q → ZMod 2 //
      IsCentralTwoCocycle c ∧ w.ColumnsNormalized c} ≤ 2 ^ m) :
    Module.finrank (ZMod 2) (ExponentTwoLayerSpace (FreeGroup.lift w.generator).ker) ≤ m := by
  classical
  let F := FreeGroup I
  let f : F →* Q := FreeGroup.lift w.generator
  let R := f.ker
  let C := (exponentTwoLayer R).subgroupOf R
  let V := ExponentTwoLayerSpace R
  let D := Module.Dual (ZMod 2) V
  let val : R →* ExponentTwoLayerQuotient R := QuotientGroup.mk' C
  let s (q : Q) : F := ((w.word q).map FreeGroup.of).prod
  have hfs (q : Q) : f (s q) = q := by
    change f (((w.word q).map FreeGroup.of).prod) = q
    have hgen : (f : F → Q) ∘ FreeGroup.of = w.generator :=
      funext fun i => FreeGroup.lift_apply_of
    rw [map_list_prod, List.map_map, hgen, w.prod_word]
  have hs₁ : s 1 = 1 := by simp [s, w.word_one]
  have hsgen (i : I) : s (w.generator i) = FreeGroup.of i := by
    simp [s, w.word_generator]
  let kernelPart (x : F) : R :=
    ⟨x * (s (f x))⁻¹, by
      change f (x * (s (f x))⁻¹) = 1
      rw [map_mul, map_inv, hfs, mul_inv_cancel]⟩
  let deviation (a b : Q) : R :=
    ⟨s a * s b * (s (a * b))⁻¹, by
      change f (s a * s b * (s (a * b))⁻¹) = 1
      rw [map_mul, map_mul, map_inv, hfs, hfs, hfs, mul_inv_cancel]⟩
  let conj (x : F) (y : R) : R :=
    ⟨x * (y : F) * x⁻¹, (inferInstance : R.Normal).conj_mem _ y.property x⟩
  let ψ (φ : D) (y : R) : ZMod 2 := φ (Additive.ofMul (val y))
  have hψ₁ (φ : D) : ψ φ 1 = 0 := by
    change φ (Additive.ofMul (val 1)) = 0
    rw [map_one]
    exact map_zero φ
  have hψmul (φ : D) (x y : R) : ψ φ (x * y) = ψ φ x + ψ φ y := by
    change φ (Additive.ofMul (val (x * y))) = _
    rw [map_mul]
    exact map_add φ _ _
  have hψconj (φ : D) (x : F) (y : R) : ψ φ (conj x y) = ψ φ y := by
    change φ (Additive.ofMul (val (conj x y))) = _
    rw [show val (conj x y) = val y from central_relation_layer_conjugation R x y]
  let factor (φ : D) (a b : Q) : ZMod 2 := ψ φ (deviation a b)
  have hfactor (φ : D) : IsCentralTwoCocycle (factor φ) := by
    refine ⟨fun a b c => ?_, fun a => ?_, fun a => ?_⟩
    · have h : deviation a b * deviation (a * b) c =
          conj (s a) (deviation b c) * deviation a (b * c) := by
        apply Subtype.ext
        change s a * s b * (s (a * b))⁻¹ * (s (a * b) * s c * (s ((a * b) * c))⁻¹) =
          (s a * (s b * s c * (s (b * c))⁻¹) * (s a)⁻¹) *
            (s a * s (b * c) * (s (a * (b * c)))⁻¹)
        rw [mul_assoc a b c]
        exact deviation_associativity _ _ _ _ _ _
      have hc := congrArg (ψ φ) h
      rw [hψmul, hψmul, hψconj] at hc
      exact hc
    · have h : deviation 1 a = 1 := by
        apply Subtype.ext
        change s 1 * s a * (s (1 * a))⁻¹ = 1
        rw [hs₁, one_mul, one_mul, mul_inv_cancel]
      exact (congrArg (ψ φ) h).trans (hψ₁ φ)
    · have h : deviation a 1 = 1 := by
        apply Subtype.ext
        change s a * s 1 * (s (a * 1))⁻¹ = 1
        rw [hs₁, mul_one, mul_one, mul_inv_cancel]
      exact (congrArg (ψ φ) h).trans (hψ₁ φ)
  have hnorm (φ : D) : w.ColumnsNormalized (factor φ) := by
    intro a i hstep
    have hs : s (a * w.generator i) = s a * s (w.generator i) := by
      change ((w.word (a * w.generator i)).map FreeGroup.of).prod =
        ((w.word a).map FreeGroup.of).prod * ((w.word (w.generator i)).map FreeGroup.of).prod
      rw [hstep, w.word_generator, List.map_append, List.prod_append]
    have h : deviation a (w.generator i) = 1 := by
      apply Subtype.ext
      change s a * s (w.generator i) * (s (a * w.generator i))⁻¹ = 1
      rw [hs, mul_inv_cancel]
    exact (congrArg (ψ φ) h).trans (hψ₁ φ)
  have hkernelMul (x y : F) : kernelPart (x * y) =
      kernelPart x * conj (s (f x)) (kernelPart y) * deviation (f x) (f y) := by
    apply Subtype.ext
    change x * y * (s (f (x * y)))⁻¹ = (x * (s (f x))⁻¹) *
      (s (f x) * (y * (s (f y))⁻¹) * (s (f x))⁻¹) *
        (s (f x) * s (f y) * (s (f x * f y))⁻¹)
    rw [map_mul]
    exact kernel_part_product _ _ _ _ _
  have hψproduct (φ : D) (x y : F) : ψ φ (kernelPart (x * y)) =
      ψ φ (kernelPart x) + ψ φ (kernelPart y) + factor φ (f x) (f y) := by
    simp only [hkernelMul, hψmul, hψconj, factor]
  have hkernelOne : kernelPart 1 = 1 := by
    apply Subtype.ext
    change 1 * (s (f 1))⁻¹ = 1
    rw [map_one, hs₁, inv_one, one_mul]
  have hkernelGen (i : I) : kernelPart (FreeGroup.of i) = 1 := by
    apply Subtype.ext
    change FreeGroup.of i * (s (f (FreeGroup.of i)))⁻¹ = 1
    rw [show f (FreeGroup.of i) = w.generator i from FreeGroup.lift_apply_of, hsgen, mul_inv_cancel]
  have hinj : Function.Injective factor := by
    intro φ η h
    have heval (x : F) : ψ φ (kernelPart x) = ψ η (kernelPart x) := by
      induction x using FreeGroup.induction_on with
      | one => rw [hkernelOne, hψ₁, hψ₁]
      | of i => rw [hkernelGen, hψ₁, hψ₁]
      | inv_of i _ =>
        have hφ := hψproduct φ (FreeGroup.of i) (FreeGroup.of i)⁻¹
        have hη := hψproduct η (FreeGroup.of i) (FreeGroup.of i)⁻¹
        rw [mul_inv_cancel, hkernelOne, hkernelGen, hψ₁, zero_add, h] at hφ
        rw [mul_inv_cancel, hkernelOne, hkernelGen, hψ₁, zero_add] at hη
        exact add_right_cancel (hφ.symm.trans hη)
      | mul x y hx hy => rw [hψproduct, hψproduct, hx, hy, h]
    apply LinearMap.ext
    intro v
    obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective C (Additive.toMul v)
    have hx' : Additive.ofMul (val x) = v := congrArg Additive.ofMul hx
    have hxR : kernelPart (x : F) = x := by
      apply Subtype.ext
      change (x : F) * (s (f (x : F)))⁻¹ = (x : F)
      rw [show f (x : F) = 1 from x.property, hs₁, inv_one, mul_one]
    have he := heval (x : F)
    rw [hxR] at he
    simpa only [ψ, hx'] using he
  let assign (φ : D) : {c : Q → Q → ZMod 2 // IsCentralTwoCocycle c ∧ w.ColumnsNormalized c} :=
    ⟨factor φ, hfactor φ, hnorm φ⟩
  have hassign : Function.Injective assign := fun _ _ h => hinj (congrArg Subtype.val h)
  have hf : Function.Surjective f := by
    intro q
    exact ⟨s q, hfs q⟩
  let : R.FiniteIndex := by
    constructor
    rw [index_ker, MonoidHom.range_eq_top.mpr hf]
    exact Nat.card_pos.ne'
  let : Group.FG R := inferInstance
  let : Finite V := finite_exponentTwoLayerSpace R
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  have hD : Nat.card D ≤ 2 ^ m := (Nat.card_le_card_of_injective _ hassign).trans hcard
  rw [show Nat.card D = 2 ^ Module.finrank (ZMod 2) V from by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Subspace.dual_finrank_eq, Nat.card_zmod]] at hD
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp hD

end Erdos1160

/-- info: 'Erdos1160.marked_relation_layer_finrank_le_of_cocycle_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.marked_relation_layer_finrank_le_of_cocycle_card
