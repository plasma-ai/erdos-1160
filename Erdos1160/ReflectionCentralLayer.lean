module

public import Erdos1160.BinaryIntertwinerCount

/-!
# Lifting a prescribed automorphism square through a central binary layer
-/

@[expose] public section

namespace Erdos1160

open Subgroup

private def centralLayerDifference {G : Type*} [Group G] {Z : Subgroup G}
    (hZ : Z ≤ center G) (k : MulAut G) (hk : ∀ g, k g / g ∈ Z) : G →* Z where
  toFun g := ⟨k g / g, hk g⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := by
    apply Subtype.ext
    show k (a * b) / (a * b) = (k a / a) * (k b / b)
    have hcomm : Commute a (k b / b) :=
      (mem_center_iff.mp (hZ (hk b)) a)
    calc
      _ = k a * ((k b / b) * b) / (a * b) := by simp only [map_mul, div_mul_cancel]
      _ = (k a / a) * (a * (k b / b)) * b / (a * b) := by
        rw [← mul_assoc (k a / a), div_mul_cancel (k a) a, mul_assoc (k a)]
      _ = _ := by
        rw [hcomm.eq, ← mul_assoc (k a / a), mul_assoc ((k a / a) * (k b / b)), mul_div_cancel_right]

private theorem centralLayerDifference_eq_one_of_mem {G : Type*} [Group G] {Z : Subgroup G}
    (hZ : Z ≤ center G) (hZ₂ : ∀ z : Z, z ^ 2 = 1)
    (k : MulAut G) (hk : ∀ g, k g / g ∈ Z) {g : G}
    (hg : g ∈ exponentTwoLayer (⊤ : Subgroup G)) :
    centralLayerDifference hZ k hk g = 1 := by
  let f := centralLayerDifference hZ k hk
  apply exponentTwoLayer_top_le_ker f (fun a b => ?_) (fun a => hZ₂ (f a)) hg
  show f a * f b = f b * f a
  apply Subtype.ext
  exact mem_center_iff.mp (hZ (f b).property) (f a)

private theorem centralLayerDifference_involutive {G : Type*} [Group G] {Z : Subgroup G}
    (hZ : Z ≤ center G) (hZ₂ : ∀ z : Z, z ^ 2 = 1)
    (hR : Z ≤ exponentTwoLayer (⊤ : Subgroup G))
    (k : MulAut G) (hk : ∀ g, k g / g ∈ Z) :
    k ^ 2 = 1 := by
  let f := centralLayerDifference hZ k hk
  have hformula (g : G) : k g = (f g : G) * g := (div_mul_cancel _ _).symm
  ext g
  change k (k g) = g
  have hfixed : f (f g : G) = 1 :=
    centralLayerDifference_eq_one_of_mem hZ hZ₂ k hk (hR (f g).property)
  have hs : (f g : G) * (f g : G) = 1 :=
    congrArg Subtype.val (by simpa only [pow_two] using hZ₂ (f g))
  calc
    _ = k ((f g : G) * g) := congrArg k (hformula g)
    _ = (f (f g : G) : G) * (f g : G) * ((f g : G) * g) := by
      rw [map_mul, hformula (f g : G), ← hformula g]
    _ = _ := by rw [hfixed]; change 1 * _ * (_ * g) = g; rw [one_mul, ← mul_assoc, hs, one_mul]

section

variable {G V W : Type*} [Group G]
  [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
  [AddCommGroup W] [Module (ZMod 2) W] [Finite W]

/-- Among the automorphisms inducing a fixed action modulo a central binary
layer in the Frattini subgroup, a prescribed square cuts the layer count
according to the rank of the displacement on the elementary quotient. -/
theorem card_fixed_square_lifts_central_binary_layer_le
    (Z : Subgroup G) [Z.Normal] (hZ : Z ≤ center G)
    (hR : Z ≤ exponentTwoLayer (⊤ : Subgroup G))
    (q : (G ⧸ exponentTwoLayer (⊤ : Subgroup G)) ≃* Multiplicative V)
    (eZ : Z ≃* Multiplicative W) (a : MulAut G)
    (A : V →ₗ[ZMod 2] V) (B : W →ₗ[ZMod 2] W) (hA : A.comp A = LinearMap.id)
    (hq : ∀ g : G, Multiplicative.toAdd (q (QuotientGroup.mk (a g))) =
      A (Multiplicative.toAdd (q (QuotientGroup.mk g))))
    (heZ : ∀ z : Z, a z = (eZ.symm (Multiplicative.ofAdd (B (Multiplicative.toAdd (eZ z)))) : G)) :
    Nat.card {b : MulAut G // (∀ g : G, (QuotientGroup.mk (b g) : G ⧸ Z) =
      QuotientGroup.mk (a g)) ∧ b ^ 2 = a ^ 2} ≤
        2 ^ ((Module.finrank (ZMod 2) V -
          Module.finrank (ZMod 2) (A + LinearMap.id).range) * Module.finrank (ZMod 2) W) := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let D := A + LinearMap.id
  have hD : D.comp D = 0 := by
    ext v
    have hh : A (A v) = v := LinearMap.congr_fun hA v
    have htwo (t : V) : t + t = 0 := by
      rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
    change A (A v + v) + (A v + v) = 0
    rw [map_add, hh]
    calc
      _ = (v + v) + (A v + A v) := by abel
      _ = _ := by rw [htwo, htwo, add_zero]
  let X := {b : MulAut G // (∀ g : G, (QuotientGroup.mk (b g) : G ⧸ Z) =
    QuotientGroup.mk (a g)) ∧ b ^ 2 = a ^ 2}
  let k (b : X) := b.val * a⁻¹
  have hk (b : X) (g : G) : k b g / g ∈ Z := by
    apply QuotientGroup.eq_iff_div_mem.mp
    simpa only [k, MulAut.mul_apply, MulAut.inv_apply, MulEquiv.apply_symm_apply] using
      b.property.1 (a.symm g)
  have hZ₂ (z : Z) : z ^ 2 = 1 := by
    apply eZ.injective
    rw [map_pow, map_one]
    apply Multiplicative.toAdd.injective
    change 2 • Multiplicative.toAdd (eZ z) = 0
    rw [two_nsmul, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
  let f (b : X) := centralLayerDifference hZ (k b) (hk b)
  have heq (b : X) : k b * a = a * k b := by
    have hsq : (k b * a) ^ 2 = a ^ 2 := by simpa [k, mul_assoc] using b.property.2
    have hinv : (k b)⁻¹ = k b :=
      inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using
        centralLayerDifference_involutive hZ hZ₂ hR (k b) (hk b))
    calc
      _ = (k b * a) ^ 2 * ((k b * a)⁻¹) := by simp only [pow_two, mul_inv_cancel_right]
      _ = _ := by rw [hsq, mul_inv_rev, hinv, pow_two]; simp [mul_assoc]
  have hfa (b : X) (g : G) : (f b (a g) : G) = a (f b g : G) := by
    have hh := DFunLike.congr_fun (heq b) g
    change k b (a g) = a (k b g) at hh
    change k b (a g) / a g = a (k b g / g)
    rw [map_div, hh]
  let fq (b : X) := QuotientGroup.lift R (f b) fun g hg =>
    centralLayerDifference_eq_one_of_mem hZ hZ₂ (k b) (hk b) hg
  let L (b : X) : V →ₗ[ZMod 2] W :=
    (show V →+ W from (eZ.toMonoidHom.comp ((fq b).comp q.symm.toMonoidHom)).toAdditive).toZModLinearMap 2
  have hL (b : X) (g : G) :
      L b (Multiplicative.toAdd (q (QuotientGroup.mk g))) = Multiplicative.toAdd (eZ (f b g)) := by
    change Multiplicative.toAdd (eZ (fq b (q.symm (q (QuotientGroup.mk g))))) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  have hcode (b : X) : (L b).comp D = (B + LinearMap.id).comp (L b) := by
    ext v
    obtain ⟨g, hg⟩ := (q.surjective.comp (QuotientGroup.mk'_surjective R)) (Multiplicative.ofAdd v)
    change q (QuotientGroup.mk g) = Multiplicative.ofAdd v at hg
    have hv : v = Multiplicative.toAdd (q (QuotientGroup.mk g)) :=
      (congrArg Multiplicative.toAdd hg).symm
    rw [hv]
    simp only [D, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.id_apply, map_add,
      ← hq, hL, add_left_inj]
    have hh := (hfa b g).trans (heZ (f b g))
    have hh' : f b (a g) = eZ.symm (Multiplicative.ofAdd (B (Multiplicative.toAdd (eZ (f b g))))) :=
      Subtype.ext hh
    rw [hh', MulEquiv.apply_symm_apply]
    rfl
  let code (b : X) : {F : V →ₗ[ZMod 2] W // F.comp D = (B + LinearMap.id).comp F} :=
    ⟨L b, hcode b⟩
  have hinj : Function.Injective code := by
    intro b c h
    have hLc := congrArg Subtype.val h
    have hf (g : G) : f b g = f c g := by
      apply eZ.injective
      apply Multiplicative.toAdd.injective
      rw [← hL, ← hL]
      exact LinearMap.congr_fun hLc _
    have hk' : k b = k c := by
      ext g
      exact div_left_inj.mp (congrArg Subtype.val (hf g))
    exact Subtype.ext (mul_right_cancel hk')
  let : Finite (V →ₗ[ZMod 2] W) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  exact (Nat.card_le_card_of_injective code hinj).trans
    (card_binary_intertwiners_le D (B + LinearMap.id) hD)

end

end Erdos1160

/-- info: 'Erdos1160.card_fixed_square_lifts_central_binary_layer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_fixed_square_lifts_central_binary_layer_le
