module

public import Erdos1160.InverterSquareKernelFiber
public import Erdos1160.ReflectionSquareRecurrence
import all Erdos1160.ReflectionCentralLayer
import all Erdos1160.ReflectionSquareRecurrence

/-!
# Prescribed-square inverter lifts through a central binary layer

The difference of two lifts is a linear map from the Frattini quotient
to the layer. A common square and inversion of a common rotation force
this map to intertwine both actions.
-/

@[expose] public section

namespace Erdos1160

open Subgroup

variable {G V W : Type*} [Group G]
  [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
  [AddCommGroup W] [Module (ZMod 2) W] [Finite W]

/-- A prescribed-square inverter fibre through a central binary layer
in the Frattini subgroup injects into the simultaneous intertwiners. -/
theorem card_inverters_with_square_le_central_binary_intertwiners
    (Z : Subgroup G) [Z.Characteristic] (hZ : Z ≤ center G)
    (hR : Z ≤ exponentTwoLayer (⊤ : Subgroup G))
    (q : (G ⧸ exponentTwoLayer (⊤ : Subgroup G)) ≃* Multiplicative V)
    (eZ : Z ≃* Multiplicative W) {a b : MulAut G} (hb : b * a = a⁻¹ * b)
    (aV bV : V →ₗ[ZMod 2] V) (aW bW : W →ₗ[ZMod 2] W)
    (haV : ∀ g : G, (q (QuotientGroup.mk (a g))).toAdd = aV (q (QuotientGroup.mk g)).toAdd)
    (hbV : ∀ g : G, (q (QuotientGroup.mk (b g))).toAdd = bV (q (QuotientGroup.mk g)).toAdd)
    (haW : ∀ z : Z, a z = (eZ.symm (Multiplicative.ofAdd (aW (eZ z).toAdd)) : G))
    (hbW : ∀ z : Z, b z = (eZ.symm (Multiplicative.ofAdd (bW (eZ z).toAdd)) : G)) :
    Nat.card {c : MulAut G // (∀ g : G, (QuotientGroup.mk (c g) : G ⧸ Z) =
      QuotientGroup.mk (b g)) ∧ c * a = a⁻¹ * c ∧ c ^ 2 = b ^ 2} ≤
      Nat.card {L : V →ₗ[ZMod 2] W // L.comp aV = aW.comp L ∧ L.comp bV = bW.comp L} := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let p := characteristicQuotientAction Z
  let C := (centralizer ({a, b} : Set (MulAut G))).subgroupOf p.ker
  have hZ₂ (z : Z) : z ^ 2 = 1 := by
    apply eZ.injective
    rw [map_pow, map_one]
    apply Multiplicative.toAdd.injective
    change 2 • (eZ z).toAdd = 0
    rw [← Nat.cast_smul_eq_nsmul (R := ZMod 2), show ((2 : ℕ) : ZMod 2) = 0 by decide, zero_smul]
  have hoff (u : MulAut G) (hu : u ∈ p.ker) (g : G) : u g / g ∈ Z := by
    apply QuotientGroup.eq_iff_div_mem.mp
    exact DFunLike.congr_fun (MonoidHom.mem_ker.mp hu) (QuotientGroup.mk g : G ⧸ Z)
  have hker (u : MulAut G) (hu : u ∈ p.ker) : u ^ 2 = 1 :=
    centralLayerDifference_involutive hZ hZ₂ hR u (hoff u hu)
  let k (x : C) : MulAut G := x.val
  let f (x : C) := centralLayerDifference hZ (k x) (hoff (k x) x.val.property)
  let fq (x : C) := QuotientGroup.lift R (f x) fun g hg =>
    centralLayerDifference_eq_one_of_mem hZ hZ₂ (k x) (hoff (k x) x.val.property) hg
  let L (x : C) : V →ₗ[ZMod 2] W :=
    (show V →+ W from (eZ.toMonoidHom.comp ((fq x).comp q.symm.toMonoidHom)).toAdditive).toZModLinearMap 2
  have hL (x : C) (g : G) : L x (q (QuotientGroup.mk g)).toAdd = (eZ (f x g)).toAdd := by
    change (eZ (fq x (q.symm (q (QuotientGroup.mk g))))).toAdd = (eZ (f x g)).toAdd
    rw [MulEquiv.symm_apply_apply]
    rfl
  have hequiv (x : C) (u : MulAut G) (uV : V →ₗ[ZMod 2] V) (uW : W →ₗ[ZMod 2] W)
      (hu : u ∈ ({a, b} : Set (MulAut G)))
      (huV : ∀ g : G, (q (QuotientGroup.mk (u g))).toAdd = uV (q (QuotientGroup.mk g)).toAdd)
      (huW : ∀ z : Z, u z = (eZ.symm (Multiplicative.ofAdd (uW (eZ z).toAdd)) : G)) :
      (L x).comp uV = uW.comp (L x) := by
    ext v
    obtain ⟨g, hg⟩ := (q.surjective.comp (QuotientGroup.mk'_surjective R)) (Multiplicative.ofAdd v)
    have hv : v = (q (QuotientGroup.mk g)).toAdd := (congrArg Multiplicative.toAdd hg).symm
    change L x (uV v) = uW (L x v)
    rw [hv, ← huV, hL, hL]
    have hc := DFunLike.congr_fun (mem_centralizer_iff.mp (mem_subgroupOf.mp x.property) u hu) g
    change u (k x g) = k x (u g) at hc
    have hf : (f x (u g) : G) = u (f x g : G) := by
      change k x (u g) / u g = u (k x g / g)
      rw [map_div, hc]
    rw [show f x (u g) = eZ.symm (Multiplicative.ofAdd (uW (eZ (f x g)).toAdd)) from
      Subtype.ext (hf.trans (huW (f x g))), MulEquiv.apply_symm_apply]
    rfl
  let encode (x : C) : {F : V →ₗ[ZMod 2] W // F.comp aV = aW.comp F ∧ F.comp bV = bW.comp F} :=
    ⟨L x, hequiv x a aV aW (Set.mem_insert a _) haV haW,
      hequiv x b bV bW (Set.mem_insert_of_mem _ (Set.mem_singleton b)) hbV hbW⟩
  have hinj : Function.Injective encode := by
    intro x y h
    have hxy : L x = L y := congrArg Subtype.val h
    apply Subtype.ext
    apply Subtype.ext
    change k x = k y
    ext g
    have he : f x g = f y g := by
      apply eZ.injective
      apply Multiplicative.toAdd.injective
      rw [← hL, ← hL, hxy]
    exact div_left_inj.mp (congrArg Subtype.val he)
  have hcard :
      Nat.card {c : MulAut G // (∀ g : G, (QuotientGroup.mk (c g) : G ⧸ Z) =
        QuotientGroup.mk (b g)) ∧ c * a = a⁻¹ * c ∧ c ^ 2 = b ^ 2} =
        Nat.card {c : MulAut G // p c = p b ∧ c * a = a⁻¹ * c ∧ c ^ 2 = b ^ 2} := by
    apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
    intro c
    constructor
    · rintro ⟨hc, ha, hs⟩
      refine ⟨?_, ha, hs⟩
      ext y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective Z y
      exact hc g
    · rintro ⟨hc, ha, hs⟩
      exact ⟨fun g => DFunLike.congr_fun hc (QuotientGroup.mk g), ha, hs⟩
  let : Finite (V →ₗ[ZMod 2] W) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  rw [hcard, card_inverters_with_square_fiber_eq p hb hker]
  exact Nat.card_le_card_of_injective encode hinj

end Erdos1160

/-- info: 'Erdos1160.card_inverters_with_square_le_central_binary_intertwiners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_inverters_with_square_le_central_binary_intertwiners
