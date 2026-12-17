module

public import Erdos1160.FrattiniAutomorphism
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.FixedPointFree

/-!
# A fixed-point-free quotient action with Frattini subgroup of order two

All automorphisms fix the Frattini subgroup pointwise. If an automorphism acts
trivially on the quotient and commutes with the given action, it fixes every
quotient commutator lift. The fixed-point-free quotient action ensures such
lifts meet every coset.
-/

@[expose] public section

namespace Erdos1160

/-- An order-two Frattini subgroup and a fixed-point-free quotient action
force the centralizer in the Frattini action kernel to be trivial. -/
theorem card_frattini_kernel_centralizer_le_one_of_fixed_free
    {G : Type*} [Group G] [Finite G] (α : MulAut G) (hΦ : Nat.card (frattini G) = 2)
    (hα : ∀ v : G ⧸ frattini G, frattiniQuotientMulAut G α v = v → v = 1) :
    Nat.card ((Subgroup.centralizer ({α} : Set (MulAut G))).subgroupOf
      (frattiniQuotientMulAut G).ker) ≤ 1 := by
  let : Finite (MulAut G) := Finite.of_injective
    (fun e : MulAut G => (e : G → G)) DFunLike.coe_injective
  let Φ := frattini G
  let H := (frattiniQuotientMulAut G).ker
  let K := (Subgroup.centralizer ({α} : Set (MulAut G))).subgroupOf H
  obtain ⟨z, _, huniq⟩ := (Nat.card_eq_two_iff' (1 : Φ)).mp hΦ
  have hpoint (e : MulAut G) (x : G) (hx : x ∈ Φ) : e x = x := by
    by_cases h : x = 1
    · rw [h, map_one]
    have hmem : e x ∈ Φ := by
      rw [← Subgroup.characteristic_iff_map_eq.mp (show Φ.Characteristic from inferInstance) e]
      exact Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
    have h₁ : (⟨x, hx⟩ : Φ) ≠ 1 := fun h' => h (congrArg Subtype.val h')
    have h₂ : (⟨e x, hmem⟩ : Φ) ≠ 1 := fun h' =>
      h (e.injective ((congrArg Subtype.val h').trans (map_one e).symm))
    exact congrArg Subtype.val ((huniq _ h₂).trans (huniq _ h₁).symm)
  have hcentral (x : G) (hx : x ∈ Φ) (y : G) : Commute x y := by
    have h := hpoint (MulAut.conj y) x hx
    change y * x * y⁻¹ = x at h
    exact (mul_inv_eq_iff_eq_mul.mp h).symm
  let β := frattiniQuotientMulAut G α
  let q := QuotientGroup.mk' Φ
  have hsurj : Function.Surjective (MonoidHom.commutatorMap β) :=
    MonoidHom.FixedPointFree.commutatorMap_surjective (φ := β) hα
  have htriv (a : K) : a = 1 := by
    let e : MulAut G := a.val
    have hcomm (v : G) : e (α v) = α (e v) := DFunLike.congr_fun
      (Subgroup.mem_centralizer_singleton_iff.mp (Subgroup.mem_subgroupOf.mp a.property)) v
    have hker (v : G) : e v / v ∈ Φ :=
      QuotientGroup.eq_iff_div_mem.mp
        (DFunLike.congr_fun (MonoidHom.mem_ker.mp a.val.property) (QuotientGroup.mk v))
    have hcommutator (v : G) : e (v / α v) = v / α v := by
      let d := e v / v
      have hd : d ∈ Φ := hker v
      have he : e v = d * v := (div_mul_cancel _ _).symm
      calc
        e (v / α v) = (d * v) / (d * α v) := by
          rw [map_div, hcomm, he, map_mul, hpoint α d hd]
        _ = d * (v / α v) * d⁻¹ := by simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]
        _ = v / α v := by
          rw [(hcentral d hd (v / α v)).eq, mul_assoc, mul_inv_cancel, mul_one]
    apply Subtype.ext
    apply Subtype.ext
    apply MulEquiv.ext
    change ∀ x, e x = x
    intro x
    obtain ⟨w, hw⟩ := hsurj (q x)
    obtain ⟨v, rfl⟩ := QuotientGroup.mk'_surjective Φ w
    have hv : q (v / α v) = q x := by
      change q v / q (α v) = q x at hw
      rw [map_div]
      exact hw
    let t := v / α v
    have hd : x / t ∈ Φ := QuotientGroup.eq_iff_div_mem.mp hv.symm
    calc
      e x = e ((x / t) * t) := by rw [div_mul_cancel]
      _ = (x / t) * t := by rw [map_mul, hpoint e _ hd, hcommutator v]
      _ = x := div_mul_cancel _ _
  exact Finite.card_le_one_iff_subsingleton.mpr ⟨fun a b => (htriv a).trans (htriv b).symm⟩

end Erdos1160

/--
info: 'Erdos1160.card_frattini_kernel_centralizer_le_one_of_fixed_free' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_frattini_kernel_centralizer_le_one_of_fixed_free
