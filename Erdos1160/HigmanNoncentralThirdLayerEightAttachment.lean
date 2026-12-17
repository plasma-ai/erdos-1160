module

public import Erdos1160.HigmanNoncentralThirdLayerEightChart
public import Erdos1160.HigmanNoncentralThirdLayerFourAttachment
public import Erdos1160.NoncentralThirdLayerFullAction

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

open CyclicChartAttachment

set_option maxHeartbeats 600000 in
/-- Lift the binary upper and lower bases to a chart over the three bottom
coordinates of an order-eight third layer and a central fourth involution. -/
theorem exists_noncentralEightChart_of_lifts {G : Type*} [Group G] {d k : ℕ}
    (v : FirstSpace G ≃ₗ[ZMod 2] (Fin d → ZMod 2))
    (w : SecondSpace G ≃ₗ[ZMod 2] (Fin k → ZMod 2))
    (x : Fin d → G) (y : Fin k → SecondLayer G)
    (hx : ∀ i, v (firstClass (x i)) = Pi.single i 1)
    (hy : ∀ j, w (secondClass (y j)) = Pi.single j 1)
    (z : Fin 3 → ThirdLayer G) (hz : Function.Bijective (bitWord z))
    (hL : Nat.card (FourthLayer G) = 2) (hz0 : (z 0 : G) ∈ FourthLayer G)
    (hbit : ∀ u ∈ FourthLayer G, ∃ b : ZMod 2, u = (z 0 : G) ^ b.val) :
    ∃ (C : NoncentralEightRelatorData d k) (T : NoncentralEightChart C G),
      T.x = x ∧ T.y = (fun j => (y j : G)) ∧ T.z = (fun i => (z i : G)) ∧
      (∀ a : Idx d, a.val.1 < a.val.2 →
        (C.coeff a).1 = w (secondClass (secondCommutator (x a.val.2) (x a.val.1)))) ∧
      ∀ i, (C.coeff ⟨(i, i), le_rfl⟩).1 =
        w (secondClass ⟨(x i) ^ 2, square_mem_exponentTwoLayer (mem_top (x i))⟩) := by
  classical
  let R := SecondLayer G
  let K := ThirdLayer G
  let L := FourthLayer G
  let inc : K →* R := inclusion (exponentTwoLayer_le R)
  let T (a : CentralThirdLayerCoordinate k 3) : R := bitWord y a.1 * bitWord (inc ∘ z) a.2
  obtain ⟨hT, _, hproj, hgen⟩ := thirdLayer_words_of_lifts v w z hz x y hx hy
  have hword (a : CentralThirdLayerCoordinate k 3) :
      (T a : G) = centralThirdLayerWord (fun i => (z i : G)) (fun j => (y j : G)) a := by
    change R.subtype (bitWord y a.1 * bitWord (inc ∘ z) a.2) = _
    rw [map_mul, map_bitWord_hom, map_bitWord_hom]
    rfl
  let b (u : K) : Fin 3 → ZMod 2 := (hz.2 u).choose
  have hb (u : K) : bitWord z (b u) = u := (hz.2 u).choose_spec
  let g (u : R) : CentralThirdLayerCoordinate k 3 := (hT.2 u).choose
  have hg (u : R) : T (g u) = u := (hT.2 u).choose_spec
  have hgp (u : R) : (g u).1 = w (secondClass u) := by
    have he := hproj (g u)
    change w (secondClass (T (g u))) = (g u).1 at he
    rw [hg] at he
    exact he.symm
  have hwordK (u : K) : (u : G) = bitWord (fun i => (z i : G)) (b u) :=
    (congrArg K.subtype (hb u).symm).trans (map_bitWord_hom K.subtype z (b u))
  have hYY (a b : R) : ⁅(a : G), (b : G)⁆ ∈ L :=
    secondLayer_commutator_le_fourthLayer (commutator_mem_commutator a.property b.property)
  have hXZ (g : G) (u : K) : ⁅g, (u : G)⁆ ∈ L := mixed_commutator_mem_exponentTwoLayer u g
  have hZ2 (i : Fin 2) : (z i.succ : G) ^ 2 ∈ L := square_mem_exponentTwoLayer (z i.succ).property
  choose low hlow using fun a : {a : Idx k // a.val.1 < a.val.2} =>
    hbit _ (hYY (y a.val.val.2) (y a.val.val.1))
  choose act hact using fun (i : Fin d) (j : Fin 2) => hbit _ (hXZ (x i) (z j.succ))
  choose sqz hsqz using fun i => hbit _ (hZ2 i)
  let sq (i : Fin d) : R := ⟨(x i) ^ 2, square_mem_exponentTwoLayer (mem_top (x i))⟩
  let up (a : Idx d) : R := if a.val.1 = a.val.2 then sq a.val.1 else
    secondCommutator (x a.val.2) (x a.val.1)
  let C : NoncentralEightRelatorData d k :=
    { coeff := fun a => g (up a)
      lowerSquare := fun j => b (lowerSquareElement (y j))
      lowerComm := low
      action := fun i j => b (mixedCommutator (x i) (y j))
      baseAction := act
      baseSquare := sqz }
  have hup (a : Idx d) (ha : a.val.1 < a.val.2) :
      up a = secondCommutator (x a.val.2) (x a.val.1) := ite_eq_right (ne_of_lt ha)
  have hdiag (i : Fin d) : up ⟨(i, i), le_rfl⟩ = sq i := ite_eq_left rfl
  have hcode (a : Idx d) :
      (up a : G) = centralThirdLayerWord (fun i => (z i : G)) (fun j => (y j : G)) (C.coeff a) := by
    rw [← hword, show C.coeff a = g (up a) from rfl, hg]
  have hThird (r : R) (u : K) : Commute (r : G) (u : G) :=
    secondLayer_commute_thirdLayer_of_fourthLayer_card_two hL r u
  have hzsq : (z 0 : G) ^ 2 = 1 := congrArg Subtype.val
    (hL ▸ pow_card_eq_one' (x := (⟨z 0, hz0⟩ : L)))
  let chart : NoncentralEightChart C G :=
    { z := fun i => (z i : G)
      y := fun j => (y j : G)
      x := x
      central_z0 := normal_card_two_le_center L hL hz0
      z0_square := hzsq
      third_commute := fun i j => hThird (inc (z i)) (z j)
      third_square := hsqz
      lower_third_commute := fun i j => hThird (y i) (z j)
      lower_comm := hlow
      lower_square := fun j => hwordK (lowerSquareElement (y j))
      base_action_eq := hact
      action_eq := fun i j => hwordK (mixedCommutator (x i) (y j))
      upper_square := fun i => by rw [← hcode, hdiag]
      upper_comm := fun a ha => by rw [← hcode, hup a ha]; rfl
      generators := hgen }
  refine ⟨C, chart, rfl, rfl, rfl, fun a ha => ?_, fun i => ?_⟩
  · exact (hgp (up a)).trans (congrArg (w ∘ secondClass) (hup a ha))
  · exact (hgp (up ⟨(i, i), le_rfl⟩)).trans (congrArg (w ∘ secondClass) (hdiag i))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_noncentralEightChart_of_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_noncentralEightChart_of_lifts
