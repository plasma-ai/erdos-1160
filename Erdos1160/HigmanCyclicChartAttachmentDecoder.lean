module

public import Erdos1160.HigmanCyclicChartAttachmentBasics

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman.CyclicChartAttachment

private theorem map_ordered_word {G H : Type*} [Group G] [Group H] (f : G →* H) {d : ℕ}
    (a : Fin d → G) (v : Fin d → ZMod 2) : f (bitWord a v) = bitWord (f ∘ a) v := by
  induction d with
  | zero => exact map_one f
  | succ d ih => rw [bitWord, bitWord, map_mul, map_pow, ih]; rfl

structure CyclicLowerDecoder {G : Type*} [Group G] {k : ℕ}
    (w : SecondSpace G ≃ₗ[ZMod 2] (Fin k → ZMod 2)) (y : Fin k → SecondLayer G) (z : ThirdLayer G) where
  code : SecondLayer G → CyclicThirdLayerCoordinate k
  word : ∀ a, cyclicThirdLayerWord (z : G) (fun j => (y j : G)) (code a) = (a : G)
  first : ∀ a, (code a).1 = w (secondClass a)

private theorem exists_cyclicSecondCoordinate {G : Type*} [Group G] {k : ℕ}
    (w : SecondSpace G ≃ₗ[ZMod 2] (Fin k → ZMod 2)) (e : ThirdLayer G ≃* Multiplicative (ZMod 4))
    (y : Fin k → SecondLayer G) (z : ThirdLayer G)
    (hy : ∀ j, w (secondClass (y j)) = Pi.single j 1) (hz : e z = Multiplicative.ofAdd 1)
    (a : SecondLayer G) : ∃ b : ZMod 4,
      cyclicThirdLayerWord (z : G) (fun j => (y j : G)) (w (secondClass a), b) = (a : G) := by
  let R := SecondLayer G
  let K := ThirdLayer G
  let q := QuotientGroup.mk' (K.subgroupOf R)
  let π : R →* Multiplicative (Fin k → ZMod 2) := w.toLinearMap.toAddMonoidHom.toMultiplicativeRight.comp q
  let p := w (secondClass a)
  let u := (bitWord y p)⁻¹ * a
  have hπy (j : Fin k) : π (y j) = Multiplicative.ofAdd (Pi.single j 1) := congrArg Multiplicative.ofAdd (hy j)
  have hπa : π a = Multiplicative.ofAdd p := rfl
  have hπu : π u = 1 := by
    change π ((bitWord y p)⁻¹ * a) = 1
    rw [map_mul, map_inv, map_bitWord_coordinates π y hπy, hπa, inv_mul_cancel]
  have hqu : q u = 1 := by
    have hwu : w (Additive.ofMul (q u)) = 0 := congrArg Multiplicative.toAdd hπu
    exact Additive.ofMul.injective (w.injective (hwu.trans w.map_zero.symm))
  have hu : (u : G) ∈ K := by
    change u ∈ q.ker at hqu
    rw [show q.ker = K.subgroupOf R from QuotientGroup.ker_mk' _] at hqu
    exact hqu
  let uK : K := ⟨u, hu⟩
  refine ⟨(e uK).toAdd, ?_⟩
  change bitWord (R.subtype ∘ y) p * (z : G) ^ (e uK).toAdd.val = (a : G)
  rw [cyclicGenerator_pow e z hz, ← map_ordered_word R.subtype y p]
  change R.subtype (bitWord y p) * (e.symm (e uK) : G) = (a : G)
  rw [e.symm_apply_apply]
  change R.subtype (bitWord y p * u) = (a : G)
  exact congrArg R.subtype (mul_inv_cancel_left (bitWord y p) a)

theorem exists_cyclicLowerDecoder {G : Type*} [Group G] {k : ℕ}
    (w : SecondSpace G ≃ₗ[ZMod 2] (Fin k → ZMod 2)) (e : ThirdLayer G ≃* Multiplicative (ZMod 4))
    (y : Fin k → SecondLayer G) (z : ThirdLayer G)
    (hy : ∀ j, w (secondClass (y j)) = Pi.single j 1) (hz : e z = Multiplicative.ofAdd 1) :
    Nonempty (CyclicLowerDecoder w y z) := by
  choose b hb using exists_cyclicSecondCoordinate w e y z hy hz
  exact ⟨⟨fun a => (w (secondClass a), b a), hb, fun _ => rfl⟩⟩

end Erdos1160.Higman.CyclicChartAttachment
