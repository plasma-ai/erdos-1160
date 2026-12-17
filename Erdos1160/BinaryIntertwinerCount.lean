module

public import Erdos1160.BinarySquareZeroCount
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Intertwining maps from a binary space with square-zero displacement
-/

@[expose] public section

namespace Erdos1160

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
  [AddCommGroup W] [Module (ZMod 2) W] [Finite W]

/-- A map intertwining a square-zero displacement with another displacement is
determined by its restriction to any complement of the source displacement image. -/
theorem card_binary_intertwiners_le (D : V →ₗ[ZMod 2] V) (E : W →ₗ[ZMod 2] W)
    (hD : D.comp D = 0) :
    Nat.card {f : V →ₗ[ZMod 2] W // f.comp D = E.comp f} ≤
      2 ^ ((Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) D.range) *
        Module.finrank (ZMod 2) W) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let : Module.Finite (ZMod 2) W := Module.Finite.of_finite
  obtain ⟨U, hU⟩ := D.range.exists_isCompl
  let F := {f : V →ₗ[ZMod 2] W // f.comp D = E.comp f}
  let code (f : F) : U →ₗ[ZMod 2] W := f.val.comp U.subtype
  have hsplit (v : V) : ∃ a ∈ D.range, ∃ b ∈ U, a + b = v :=
    Submodule.mem_sup.mp (hU.sup_eq_top ▸ Submodule.mem_top)
  have hzero (a : V) (ha : a ∈ D.range) : D a = 0 :=
    LinearMap.range_le_ker_iff.mpr hD ha
  have hinj : Function.Injective code := by
    intro f g he
    have hUeq (b : V) (hb : b ∈ U) : f.val b = g.val b :=
      LinearMap.congr_fun he ⟨b, hb⟩
    have hRange (a : V) (ha : a ∈ D.range) : f.val a = g.val a := by
      obtain ⟨v, rfl⟩ := ha
      obtain ⟨c, hc, b, hb, rfl⟩ := hsplit v
      simp only [map_add, hzero c hc, zero_add]
      exact (LinearMap.congr_fun f.property b).trans
        ((congrArg E (hUeq b hb)).trans (LinearMap.congr_fun g.property b).symm)
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    obtain ⟨a, ha, b, hb, rfl⟩ := hsplit v
    rw [map_add, map_add, hRange a ha, hUeq b hb]
  have hdim := Submodule.finrank_add_eq_of_isCompl hU
  have hUdim : Module.finrank (ZMod 2) U =
      Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) D.range := by omega
  let : Finite (U →ₗ[ZMod 2] W) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  refine (Nat.card_le_card_of_injective code hinj).trans_eq ?_
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, Module.finrank_linearMap, hUdim]

end Erdos1160

/-- info: 'Erdos1160.card_binary_intertwiners_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_binary_intertwiners_le
