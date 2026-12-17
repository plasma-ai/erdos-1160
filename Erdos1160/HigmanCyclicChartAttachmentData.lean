module

public import Erdos1160.HigmanCyclicChartAttachmentPresentation

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman.CyclicChartAttachment

structure CyclicDiagonalChartData {G : Type*} [Group G] {d k r : ℕ} (hk : r ≤ k)
    (w : SecondSpace G ≃ₗ[ZMod 2] (Fin k → ZMod 2)) (e : ThirdLayer G ≃* Multiplicative (ZMod 4)) where
  relators : CyclicThirdLayerRelatorData d k
  x : Fin d → G
  chart : Nonempty (CyclicThirdLayerChart relators G)
  action : relators.action = fun i j => diagonalCommutatorPairing hk i (Pi.single j 1)
  strictCoeff : ∀ p : Idx d, p.val.1 < p.val.2 →
    (relators.coeff p).1 = w (secondClass (secondCommutator (x p.val.1) (x p.val.2)))
  actionLift : ∀ (i : Fin d) (a : SecondLayer G),
    cyclicActionValue e (diagonalCommutatorPairing hk i (w (secondClass a))) = ⁅(a : G), x i⁆

theorem exists_cyclicDiagonalChartData {G : Type*} [Group G] [Finite G] {d k r : ℕ} (hk : r ≤ k)
    (v : FirstSpace G ≃ₗ[ZMod 2] (Fin d → ZMod 2)) (w : SecondSpace G ≃ₗ[ZMod 2] (Fin k → ZMod 2))
    (hcent : ThirdLayer G ≤ center G) (e : ThirdLayer G ≃* Multiplicative (ZMod 4))
    (c : SecondSpace G →ₗ[ZMod 2] FirstSpace G →ₗ[ZMod 2] ZMod 2)
    (hc : ∀ (a : SecondLayer G) (x : G), cyclicActionValue e (c (secondClass a) (firstClass x)) = ⁅(a : G), x⁆)
    (hd : ∀ i a, c a (v.symm (Pi.single i 1)) = diagonalCommutatorPairing hk i (w a)) :
    Nonempty (CyclicDiagonalChartData (d := d) hk w e) := by
  obtain ⟨x, y, z, hx, hy, hz, _, hgen⟩ := exists_thirdLayer_cyclic_word_coordinates v w e
  obtain ⟨D⟩ := exists_cyclicLowerDecoder w e y z hy hz
  have hAction (i : Fin d) (a : SecondLayer G) :
      cyclicActionValue e (diagonalCommutatorPairing hk i (w (secondClass a))) = ⁅(a : G), x i⁆ := by
    have hv : firstClass (x i) = v.symm (Pi.single i 1) := by
      apply v.injective
      rw [LinearEquiv.apply_symm_apply]
      exact hx i
    rw [← hd, ← hv]
    exact hc a (x i)
  refine ⟨⟨cyclicDiagonalRelators hk e x y D.code, x,
    cyclicDiagonalRelators_chart hk hcent w e x y z D hy hz hgen hAction, rfl, ?_, hAction⟩⟩
  intro p hp
  change (if p.val.1 = p.val.2 then D.code _ else D.code (secondCommutator (x p.val.1) (x p.val.2))).1 = _
  rw [ite_eq_right hp.ne, D.first]


end Erdos1160.Higman.CyclicChartAttachment
