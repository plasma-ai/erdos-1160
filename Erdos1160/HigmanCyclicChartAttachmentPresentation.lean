module

public import Erdos1160.HigmanCyclicChartAttachmentDecoder

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman.CyclicChartAttachment

def cyclicDiagonalRelators {G : Type*} [Group G] {d k r : ℕ} (hk : r ≤ k)
    (e : ThirdLayer G ≃* Multiplicative (ZMod 4)) (x : Fin d → G) (y : Fin k → SecondLayer G)
    (code : SecondLayer G → CyclicThirdLayerCoordinate k) : CyclicThirdLayerRelatorData d k where
  coeff p := if p.val.1 = p.val.2 then code ⟨(x p.val.1) ^ 2, square_mem_exponentTwoLayer (mem_top _)⟩
    else code (secondCommutator (x p.val.1) (x p.val.2))
  lowerSquare j := (e ⟨(y j : G) ^ 2, square_mem_exponentTwoLayer (y j).property⟩).toAdd
  action i j := diagonalCommutatorPairing hk i (Pi.single j 1)

theorem cyclicDiagonalRelators_chart {G : Type*} [Group G] [Finite G] {d k r : ℕ} (hk : r ≤ k)
    (hcent : ThirdLayer G ≤ center G) (w : SecondSpace G ≃ₗ[ZMod 2] (Fin k → ZMod 2))
    (e : ThirdLayer G ≃* Multiplicative (ZMod 4)) (x : Fin d → G) (y : Fin k → SecondLayer G)
    (z : ThirdLayer G) (D : CyclicLowerDecoder w y z)
    (hy : ∀ j, w (secondClass (y j)) = Pi.single j 1) (hz : e z = Multiplicative.ofAdd 1)
    (hgen : ∀ L : Subgroup G, (∀ i, x i ∈ L) → (∀ j, (y j : G) ∈ L) → (z : G) ∈ L → L = ⊤)
    (hAction : ∀ (i : Fin d) (a : SecondLayer G),
      cyclicActionValue e (diagonalCommutatorPairing hk i (w (secondClass a))) = ⁅(a : G), x i⁆) :
    Nonempty (CyclicThirdLayerChart (cyclicDiagonalRelators hk e x y D.code) G) := by
  let Z : G := z
  let Y (j : Fin k) : G := y j
  have hcard := (Nat.card_congr e.toEquiv).trans (Nat.card_zmod 4)
  have hz_fourth : Z ^ 4 = 1 := congrArg Subtype.val
    ((congrArg (fun m : ℕ => z ^ m) hcard.symm).trans pow_card_eq_one')
  refine ⟨{
    z := Z
    y := Y
    x := x
    central_z := hcent z.property
    z_fourth := hz_fourth
    lower_comm := fun i j => commute_of_central_nextLayer_of_le_exponentTwoLayer hcent le_rfl (y i) (y j)
    lower_square := ?_
    action_eq := ?_
    upper_square := ?_
    upper_comm := ?_
    generators := ?_ }⟩
  · intro j
    let a : ThirdLayer G := ⟨(Y j) ^ 2, square_mem_exponentTwoLayer (y j).property⟩
    change (Y j) ^ 2 = Z ^ (e a).toAdd.val
    rw [cyclicGenerator_pow e z hz]
    change (Y j) ^ 2 = (e.symm (e a) : G)
    rw [e.symm_apply_apply]
  · intro i j
    change ⁅x i, (y j : G)⁆ = Z ^ (2 * (diagonalCommutatorPairing hk i (Pi.single j 1)).val)
    rw [cyclicGenerator_action_pow e z hz, ← hy j, hAction, thirdLayer_commutator_swap_of_central hcent]
  · intro i
    change (x i) ^ 2 = cyclicThirdLayerWord Z Y (if i = i then D.code _ else _)
    rw [ite_eq_left rfl, D.word]
  · intro p hp
    change ⁅x p.val.1, x p.val.2⁆ = cyclicThirdLayerWord Z Y
      (if p.val.1 = p.val.2 then _ else D.code (secondCommutator (x p.val.1) (x p.val.2)))
    rw [ite_eq_right hp.ne, D.word]
    rfl
  · apply hgen
    · intro i
      exact subset_closure ⟨i.natAdd (2 + k), cyclicThirdLayerGenerators_upper Z Y x i⟩
    · intro j
      exact subset_closure ⟨(j.natAdd 2).castAdd d, cyclicThirdLayerGenerators_lower Z Y x j⟩
    · exact subset_closure ⟨((1 : Fin 2).castAdd k).castAdd d, by
        simpa only [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using cyclicThirdLayerGenerators_central Z Y x 1⟩


end Erdos1160.Higman.CyclicChartAttachment
