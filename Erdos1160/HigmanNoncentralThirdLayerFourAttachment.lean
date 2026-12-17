module

public import Erdos1160.HigmanNoncentralThirdLayerFourChart
public import Erdos1160.ThirdLayerWordLifts
public import Erdos1160.HigmanNoncentralThirdLayerFourProjection

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

open CyclicChartAttachment

/-- Choose normalized upper and lower lifts for any two binary coordinate maps. -/
theorem exists_noncentralFour_basis_lifts {G : Type*} [Group G] {d k : ℕ}
    (v : FirstSpace G ≃ₗ[ZMod 2] (Fin d → ZMod 2))
    (w : SecondSpace G ≃ₗ[ZMod 2] (Fin k → ZMod 2)) :
    ∃ (x : Fin d → G) (y : Fin k → SecondLayer G),
      (∀ i, v (firstClass (x i)) = Pi.single i 1) ∧
      ∀ j, w (secondClass (y j)) = Pi.single j 1 := by
  choose x hx using fun i : Fin d => QuotientGroup.mk'_surjective
    ((SecondLayer G).subgroupOf (⊤ : Subgroup G)) (v.symm (Pi.single i 1)).toMul
  choose y hy using fun j : Fin k => QuotientGroup.mk'_surjective
    ((ThirdLayer G).subgroupOf (SecondLayer G)) (w.symm (Pi.single j 1)).toMul
  refine ⟨fun i => x i, y, fun i => ?_, fun j => ?_⟩
  · change v (Additive.ofMul (QuotientGroup.mk' _ (x i))) = _
    rw [hx, ofMul_toMul, LinearEquiv.apply_symm_apply]
  · change w (Additive.ofMul (QuotientGroup.mk' _ (y j))) = _
    rw [hy, ofMul_toMul, LinearEquiv.apply_symm_apply]

/-- The second bottom coordinate is the projection modulo the distinguished involution. -/
theorem noncentralFour_bitWord_projection {G : Type*} [Group G]
    (z : Fin 2 → ThirdLayer G) (p : ThirdLayer G →* Multiplicative (ZMod 2))
    (h0 : p (z 0) = 1) (h1 : p (z 1) = Multiplicative.ofAdd 1) (b : Fin 2 → ZMod 2) :
    (p (bitWord z b)).toAdd = b 1 := by
  rw [map_bitWord, Fin.prod_univ_two, h0, h1, one_pow, one_mul, toAdd_pow]
  change (b 1).val • (1 : ZMod 2) = b 1
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

set_option maxHeartbeats 600000 in
/-- The layer coordinates give a relator chart with its upper and mixed projections. -/
theorem exists_noncentralFourChart_of_lifts {G : Type*} [Group G] {d k : ℕ}
    (v : FirstSpace G ≃ₗ[ZMod 2] (Fin d → ZMod 2))
    (w : SecondSpace G ≃ₗ[ZMod 2] (Fin k → ZMod 2))
    (x : Fin d → G) (y : Fin k → SecondLayer G)
    (hx : ∀ i, v (firstClass (x i)) = Pi.single i 1)
    (hy : ∀ j, w (secondClass (y j)) = Pi.single j 1)
    (z : Fin 2 → ThirdLayer G) (hz : Function.Bijective (bitWord z))
    (p : ThirdLayer G →* Multiplicative (ZMod 2))
    (hp0 : p (z 0) = 1) (hp1 : p (z 1) = Multiplicative.ofAdd 1)
    (hcent : (z 0 : G) ∈ center G) (hz0 : (z 0 : G) ^ 2 = 1)
    {L : Subgroup G} (hL : ∀ u ∈ L, ∃ b : ZMod 2, u = (z 0 : G) ^ b.val)
    (hz1 : (z 1 : G) ^ 2 ∈ L)
    (hyz : ∀ j, Commute (y j : G) (z 1 : G))
    (hyy : ∀ a b : SecondLayer G, ⁅(a : G), (b : G)⁆ ∈ L)
    (hxz : ∀ g : G, ⁅g, (z 1 : G)⁆ ∈ L) :
    ∃ (C : NoncentralFourRelatorData d k) (T : NoncentralFourChart C G),
      T.x = x ∧ T.y = (fun j => (y j : G)) ∧ T.z = (fun i => (z i : G)) ∧
      (∀ a : Idx d, a.val.1 < a.val.2 →
        (C.coeff a).1 = w (secondClass (secondCommutator (x a.val.1) (x a.val.2)))) ∧
      (∀ i, (C.coeff ⟨(i, i), le_rfl⟩).1 =
        w (secondClass ⟨(x i)^2, square_mem_exponentTwoLayer (mem_top (x i))⟩)) ∧
      (∀ i j, C.action i j 1 = (p (mixedCommutator (x i) (y j))).toAdd) := by
  classical
  let R := SecondLayer G
  let K := ThirdLayer G
  let inc : K →* R := inclusion (exponentTwoLayer_le R)
  let T (a : CentralThirdLayerCoordinate k 2) : R := bitWord y a.1 * bitWord (inc ∘ z) a.2
  obtain ⟨hT, _, hproj, hgen⟩ := thirdLayer_words_of_lifts v w z hz x y hx hy
  have hword (a : CentralThirdLayerCoordinate k 2) :
      (T a : G) = centralThirdLayerWord (fun i => (z i : G)) (fun j => (y j : G)) a := by
    change R.subtype (bitWord y a.1 * bitWord (inc ∘ z) a.2) = _
    rw [map_mul, map_bitWord_hom, map_bitWord_hom]
    rfl
  let b (u : K) : Fin 2 → ZMod 2 := (hz.2 u).choose
  have hb (u : K) : bitWord z (b u) = u := hz.2 u |>.choose_spec
  let g (u : R) : CentralThirdLayerCoordinate k 2 := hT.2 u |>.choose
  have hg (u : R) : T (g u) = u := hT.2 u |>.choose_spec
  have hgp (u : R) : (g u).1 = w (secondClass u) := by
    have hh := hproj (g u)
    change w (secondClass (T (g u))) = (g u).1 at hh
    rw [hg] at hh
    exact hh.symm
  have hwordK (u : K) : (u : G) = bitWord (fun i => (z i : G)) (b u) := by
    exact (congrArg K.subtype (hb u).symm).trans (map_bitWord_hom K.subtype z (b u))
  choose low hlow using fun a : {a : Idx k // a.val.1 < a.val.2} =>
    hL _ (hyy (y a.val.val.1) (y a.val.val.2))
  choose act hact using fun i : Fin d => hL _ (hxz (x i))
  obtain ⟨s, hs⟩ := hL _ hz1
  let sq (i : Fin d) : R := ⟨(x i)^2, square_mem_exponentTwoLayer (mem_top (x i))⟩
  let up (a : Idx d) : R := if a.val.1 = a.val.2 then sq a.val.1 else
    secondCommutator (x a.val.1) (x a.val.2)
  let C : NoncentralFourRelatorData d k :=
    { coeff := fun a => g (up a)
      lowerSquare := fun j => b (lowerSquareElement (y j))
      lowerComm := low
      action := fun i j => b (mixedCommutator (x i) (y j))
      baseAction := act
      baseSquare := s }
  have hup (a : Idx d) (ha : a.val.1 < a.val.2) :
      up a = secondCommutator (x a.val.1) (x a.val.2) := ite_eq_right (ne_of_lt ha)
  have hdiag (i : Fin d) : up ⟨(i, i), le_rfl⟩ = sq i := ite_eq_left rfl
  have hcode (a : Idx d) :
      (up a : G) = centralThirdLayerWord (fun i => (z i : G)) (fun j => (y j : G)) (C.coeff a) := by
    rw [← hword, show C.coeff a = g (up a) from rfl, hg]
  let chart : NoncentralFourChart C G :=
    { z := fun i => (z i : G)
      y := fun j => (y j : G)
      x := x
      central_z0 := hcent
      z0_square := hz0
      z1_square := hs
      lower_base_comm := hyz
      lower_comm := hlow
      lower_square := fun j => hwordK (lowerSquareElement (y j))
      base_action_eq := hact
      action_eq := fun i j => hwordK (mixedCommutator (x i) (y j))
      upper_square := fun i => by rw [← hcode, hdiag]
      upper_comm := fun a ha => by rw [← hcode, hup a ha]; rfl
      generators := hgen }
  refine ⟨C, chart, rfl, rfl, rfl, fun a ha => ?_, fun i => ?_, fun i j => ?_⟩
  · exact (hgp (up a)).trans (congrArg (w ∘ secondClass) (hup a ha))
  · exact (hgp (up ⟨(i, i), le_rfl⟩)).trans (congrArg (w ∘ secondClass) (hdiag i))
  · exact (noncentralFour_bitWord_projection z p hp0 hp1 _).symm.trans
      (congrArg (fun u => (p u).toAdd) (hb _))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_noncentralFourChart_of_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_noncentralFourChart_of_lifts
