module

public import Erdos1160.FrattiniFixedPointLifts
public import Erdos1160.BinaryTernaryInverterBounds
import Mathlib.Tactic.Group
import all Erdos1160.BinaryTernaryInverterSplit

/-!
# Centralizing lifts of a rotation fixing the Frattini subgroup pointwise

A Frattini-trivial automorphism commuting with the rotation fixes the
differences between elements and their rotated images. Its values on
lifts of a fixed-space basis determine the automorphism.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- A rotation-fixed Frattini element commutes with the difference
between any element and its image under the rotation. -/
theorem commute_div_rotation_of_pointwise_frattini {G : Type*} [Group G]
    (a : MulAut G) (hpoint : ∀ z : frattini G, a (z : G) = z)
    (x : G) (z : frattini G) : Commute (z : G) (x / a x) := by
  have hz : x⁻¹ * (z : G) * x ∈ frattini G := by
    simpa only [inv_inv] using
      (frattini G).normal_of_characteristic.conj_mem (z : G) z.property x⁻¹
  have he := hpoint ⟨x⁻¹ * (z : G) * x, hz⟩
  change a (x⁻¹ * (z : G) * x) = x⁻¹ * (z : G) * x at he
  rw [map_mul, map_mul, map_inv, hpoint z] at he
  change (z : G) * (x / a x) = (x / a x) * (z : G)
  calc
    _ = x * (x⁻¹ * (z : G) * x) * (a x)⁻¹ := by simp only [div_eq_mul_inv]; group
    _ = x * ((a x)⁻¹ * (z : G) * a x) * (a x)⁻¹ := by rw [he]
    _ = _ := by simp only [div_eq_mul_inv]; group

/-- If an order-three automorphism of a finite two-group fixes the
Frattini subgroup pointwise, the fixed dimension of its Frattini
quotient bounds the centralizer in the Frattini automorphism kernel. -/
theorem card_frattini_kernel_centralizer_le_of_pointwise
    {G V : Type*} [Group G] [Finite G] [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (hG : IsPGroup 2 G) (a : MulAut G) (ha : orderOf a = 3)
    (e : G ⧸ frattini G ≃* Multiplicative V)
    (hpoint : ∀ z : frattini G, a (z : G) = z) :
    let α := binaryMulAutLinearEquiv V (MulAut.congr e (frattiniQuotientMulAut G a))
    Nat.card ((centralizer ({a} : Set (MulAut G))).subgroupOf
      (frattiniQuotientMulAut G).ker) ≤
      Nat.card (frattini G) ^ Module.finrank (ZMod 2) (ternaryFixed α) := by
  classical
  let Φ := frattini G
  let q := QuotientGroup.mk' Φ
  let β := frattiniQuotientMulAut G a
  let α := binaryMulAutLinearEquiv V (MulAut.congr e β)
  let p := e.toMonoidHom.comp q
  have hp : Function.Surjective p := e.surjective.comp (QuotientGroup.mk'_surjective Φ)
  have hα : α ^ 3 = 1 := by
    have hβ : β ^ 3 = 1 := by
      change frattiniQuotientMulAut G a ^ 3 = 1
      rw [← map_pow, ← ha, pow_orderOf_eq_one, map_one]
    dsimp only [α]
    rw [← map_pow, ← map_pow, hβ, map_one, map_one]
  have hcoord (x : G ⧸ frattini G) : e (β x) = Multiplicative.ofAdd (α (e x).toAdd) := by
    change e (β x) = e (β (e.symm (e x)))
    rw [e.symm_apply_apply]
  have hcoord' (x : G) : (p (a x)).toAdd = α (p x).toAdd :=
    congrArg Multiplicative.toAdd (hcoord (q x))
  let F := ternaryFixed α
  let : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  let b := Module.finBasis (ZMod 2) F
  let v (i : Fin (Module.finrank (ZMod 2) F)) : V := b i
  let fixedCoset (i : Fin (Module.finrank (ZMod 2) F)) := e.symm (Multiplicative.ofAdd (v i))
  have hv (i : Fin (Module.finrank (ZMod 2) F)) : β (fixedCoset i) = fixedCoset i := by
    apply e.injective
    rw [hcoord, show e (fixedCoset i) = Multiplicative.ofAdd (v i) from e.apply_symm_apply _]
    exact congrArg Multiplicative.ofAdd ((mem_ternaryFixed_iff α (v i)).mp (b i).property)
  choose f hf hfa using fun i => exists_frattini_fixed_lift hG a ha (fixedCoset i) (hv i)
  let difference (x : G) := x / a x
  let D := closure (Set.range f ∪ Set.range difference)
  let W : Submodule (ZMod 2) V := AddSubgroup.toZModSubmodule 2 (Subgroup.toAddSubgroup' (D.map p))
  have hFixed : F ≤ W := by
    have hvSpan : Submodule.span (ZMod 2) (Set.range v) = F := by
      have h : Set.range v = F.subtype '' Set.range b := by
        change Set.range (F.subtype ∘ b) = F.subtype '' Set.range b
        rw [Set.range_comp]
      rw [h, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    rw [← hvSpan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    change Multiplicative.ofAdd (v i) ∈ D.map p
    refine ⟨f i, subset_closure (Or.inl ⟨i, rfl⟩), ?_⟩
    change e (q (f i)) = Multiplicative.ofAdd (v i)
    rw [hf]
    exact e.apply_symm_apply _
  have hMoving (y : V) : α y - α (α y) ∈ W := by
    obtain ⟨x, hx⟩ := hp (Multiplicative.ofAdd y)
    have hx' : (p x).toAdd = y := congrArg Multiplicative.toAdd hx
    change Multiplicative.ofAdd (α y - α (α y)) ∈ D.map p
    refine ⟨difference (a x), subset_closure (Or.inr ⟨a x, rfl⟩), ?_⟩
    apply Multiplicative.toAdd.injective
    change (p (a x / a (a x))).toAdd = α y - α (α y)
    rw [map_div]
    change (p (a x)).toAdd - (p (a (a x))).toAdd = _
    rw [hcoord' (a x), hcoord' x, hx']
  have hW : W = ⊤ := by
    apply top_unique
    intro x _
    have hs := W.add_mem (hFixed (ternary_trace_fixed α hα x)) (hMoving x)
    have hsum : ternaryTrace α x + (α x - α (α x)) = x := by
      change (x + α x + α (α x)) + (α x - α (α x)) = x
      calc
        _ = x + (α x + α x) := by abel
        _ = x := by rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul, add_zero]
    exact hsum ▸ hs
  have hD : D = ⊤ := by
    have hq : D.map q = ⊤ := by
      apply top_unique
      intro x _
      have hx : (e x).toAdd ∈ W := hW ▸ Submodule.mem_top
      change e x ∈ D.map p at hx
      obtain ⟨y, hy, he⟩ := mem_map.mp hx
      exact ⟨y, hy, e.injective he⟩
    apply frattini_nongenerating
    rw [sup_comm, ← QuotientGroup.comap_map_mk' Φ, hq, comap_top]
  let K := (centralizer ({a} : Set (MulAut G))).subgroupOf (frattiniQuotientMulAut G).ker
  let σ (k : K) : MulAut G := k.val
  have hcomm (k : K) : Commute (σ k) a :=
    mem_centralizer_singleton_iff.mp (mem_subgroupOf.mp k.property)
  let δ (k : K) (x : G) : Φ :=
    ⟨σ k x / x, QuotientGroup.eq_iff_div_mem.mp
      (DFunLike.congr_fun (MonoidHom.mem_ker.mp k.val.property) (QuotientGroup.mk x))⟩
  have hδ (k : K) (x : G) : (δ k x : G) * x = σ k x := div_mul_cancel _ _
  have hdiff (k : K) (x : G) : σ k (difference x) = difference x := by
    let z := δ k x
    have hx : σ k x = (z : G) * x := (hδ k x).symm
    have hy : σ k (a x) = a (σ k x) := DFunLike.congr_fun (hcomm k).eq x
    change σ k (x / a x) = x / a x
    calc
      _ = ((z : G) * x) / ((z : G) * a x) := by rw [map_div, hy, hx, map_mul, hpoint z]
      _ = (z : G) * (x / a x) * (z : G)⁻¹ := by simp only [div_eq_mul_inv]; group
      _ = _ := by rw [(commute_div_rotation_of_pointwise_frattini a hpoint x z).eq,
        mul_assoc, mul_inv_cancel, mul_one]
  let code (k : K) (i : Fin (Module.finrank (ZMod 2) F)) : Φ := δ k (f i)
  have hcode : Function.Injective code := by
    intro k l hkl
    have hh : (σ k).toMonoidHom = (σ l).toMonoidHom := by
      apply MonoidHom.eq_of_eqOn_dense hD
      rintro _ (⟨i, rfl⟩ | ⟨x, rfl⟩)
      · change σ k (f i) = σ l (f i)
        rw [← hδ k (f i), ← hδ l (f i), show δ k (f i) = δ l (f i) from congrFun hkl i]
      · exact (hdiff k x).trans (hdiff l x).symm
    exact Subtype.ext (Subtype.ext (MulEquiv.ext fun x => DFunLike.congr_fun hh x))
  change Nat.card K ≤ Nat.card Φ ^ Module.finrank (ZMod 2) F
  exact (Nat.card_le_card_of_injective code hcode).trans_eq (by rw [Nat.card_fun, Nat.card_fin])

end Erdos1160

/-- info: 'Erdos1160.card_frattini_kernel_centralizer_le_of_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_frattini_kernel_centralizer_le_of_pointwise
