module

public import Erdos1160.ExponentTwoRelationGrowthSavings

/-!
# Relations among the relative commutator generators

When a central quotient generator is the square of a chosen lift, the
corresponding commutator vanishes in the elementary cover. A commutator
with a Frattini involution also removes the square coordinate.
-/

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Erdos1160

variable {G : Type*} [Group G]

private theorem commutator_mem_layer_of_square_lift {N : Subgroup G} [N.Normal]
    (z x : G) (h : x ^ 2 * z⁻¹ ∈ N) : ⁅z, x⁆ ∈ exponentTwoLayer N := by
  let q := QuotientGroup.mk' (exponentTwoLayer N)
  let c := q (x ^ 2 * z⁻¹)
  have hc : c ∈ center (G ⧸ exponentTwoLayer N) :=
    exponentTwoLayer_quotient_central N (mem_map_of_mem q h)
  have hccomm : Commute c (q x) := (mem_center_iff.mp hc (q x)).symm
  have hz : q z = c⁻¹ * (q x) ^ 2 := by
    change q z = (q (x ^ 2 * z⁻¹))⁻¹ * (q x) ^ 2
    rw [map_mul, map_pow, map_inv, mul_inv_rev, inv_inv, inv_mul_cancel_right]
  have hcomm : Commute (q z) (q x) := by
    rw [hz]
    exact hccomm.inv_left.mul_left ((Commute.refl (q x)).pow_left 2)
  have hker : ⁅z, x⁆ ∈ q.ker := MonoidHom.mem_ker.mpr (by
    rw [map_commutatorElement, hcomm.commutator_eq])
  rwa [QuotientGroup.ker_mk'] at hker

/-- If the relative generator is the square of two of the four chosen
generators modulo the new kernel, the relation-layer dimension grows
by at most two. -/
theorem exponentTwoLayer_rank_four_growth_le_two_of_square_lifts
    [Group.FG G] {R N : Subgroup G} [R.Normal] [N.Normal] [N.FiniteIndex]
    (x : Fin 4 → G) (hx : closure (Set.range x) = ⊤)
    (hNR : N ≤ R) (hRN : exponentTwoLayer R ≤ N)
    (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G))
    (hindex : N.relIndex R = 2) (z : R) (hz : (z : G) ∉ N)
    (i j : Fin 4) (hij : i ≠ j)
    (hi : x i ^ 2 * (z : G)⁻¹ ∈ N)
    (hj : x j ^ 2 * (z : G)⁻¹ ∈ N) :
    Module.finrank (ZMod 2) (ExponentTwoLayerSpace N) ≤
      Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) + 2 :=
  exponentTwoLayer_rank_four_growth_le_two_of_killed_commutators x hx hNR hRN hPhi hindex z hz i j hij
    (commutator_mem_layer_of_square_lift (z : G) (x i) hi) (commutator_mem_layer_of_square_lift (z : G) (x j) hj)

/-- If the relative generator is a commutator with a Frattini involution
in the quotient by the new kernel, its square lies in the new relation layer. -/
theorem square_mem_layer_of_frattini_involution_commutator
    {R N : Subgroup G} [R.Normal] [N.Normal]
    (hNR : N ≤ R) (hRN : exponentTwoLayer R ≤ N)
    (u v z : G) (hz : z ∈ R) (hu : u ∈ exponentTwoLayer ⊤)
    (hu₂ : u ^ 2 ∈ N) (hw : ⁅u, v⁆ * z⁻¹ ∈ N) :
    z ^ 2 ∈ exponentTwoLayer N := by
  let q := QuotientGroup.mk' (exponentTwoLayer N)
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  let C := N.map q
  let U := R.map q
  have hC : C ≤ center (G ⧸ exponentTwoLayer N) := exponentTwoLayer_quotient_central N
  have hC₂ : ∀ a ∈ C, a ^ 2 = 1 := fun _ ha => exponentTwoLayer_quotient_square N ha
  have hU : ⁅U, ⊤⁆ ≤ C := by
    refine (show ⁅U, ⊤⁆ ≤ exponentTwoLayer U from le_sup_left).trans ?_
    change exponentTwoLayer (R.map q) ≤ N.map q
    rw [← exponentTwoLayer_map _ _ hq]
    exact map_mono hRN
  let w := q ⁅u, v⁆
  let b := q (⁅u, v⁆ * z⁻¹)
  have hwb : w = b * q z := by
    change q ⁅u, v⁆ = q (⁅u, v⁆ * z⁻¹) * q z
    rw [map_mul, map_inv, inv_mul_cancel_right]
  have hb : b ∈ C := mem_map_of_mem q hw
  have hwU : w ∈ U := hwb ▸ U.mul_mem (map_mono hNR hb) (mem_map_of_mem q hz)
  let f := centralCommutatorRight hC hU ⟨w, hwU⟩
  have himage (a : G ⧸ exponentTwoLayer N) : f a ∈ C :=
    hU (commutator_mem_commutator hwU (mem_top a))
  have hf := exponentTwoLayer_top_le_ker f
    (fun a b => (mem_center_iff.mp (hC (himage b)) (f a)))
    (fun a => hC₂ _ (himage a))
  have hu' : q u ∈ exponentTwoLayer ⊤ := by
    have hm := mem_map_of_mem q hu
    rwa [exponentTwoLayer_map ⊤ q hq, map_top_of_surjective q hq] at hm
  have hc : Commute w (q u) := commutatorElement_eq_one_iff_commute.mp (hf hu')
  have hwu : w = ⁅q u, q v⁆ := map_commutatorElement _ _ _
  have hcomm : Commute (q u ^ 2) (q v) := by
    rw [← map_pow]
    exact (mem_center_iff.mp (hC (mem_map_of_mem q hu₂)) (q v)).symm
  have hw₂ : w ^ 2 = 1 := by
    have h := hcomm.commutator_eq
    rw [pow_two, commutatorElement_mul_left_eq_conj_mul, ← hwu, hc.symm.eq, mul_inv_cancel_right,
      ← pow_two] at h
    exact h
  have hz₂ : q z ^ 2 = 1 := by
    have hcb : Commute b (q z) := (mem_center_iff.mp (hC hb) (q z)).symm
    rw [hwb, hcb.mul_pow, hC₂ _ hb, one_mul] at hw₂
    exact hw₂
  have hk : z ^ 2 ∈ q.ker := MonoidHom.mem_ker.mpr ((map_pow q z 2).trans hz₂)
  rwa [QuotientGroup.ker_mk'] at hk

/-- If a square root of the relative generator is central modulo its
central binary line, all relative commutator coordinates come from the
single square coordinate. -/
theorem exponentTwoLayer_growth_le_zero_of_central_line_square
    [Group.FG G] {R N : Subgroup G} [R.Normal] [N.Normal] [N.FiniteIndex]
    {ι : Type*} [Finite ι] (x : ι → G) (hx : closure (Set.range x) = ⊤)
    (hNR : N ≤ R) (hRN : exponentTwoLayer R ≤ N)
    (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G))
    (hindex : N.relIndex R = 2) (z : R) (hz : (z : G) ∉ N)
    (u : G) (hsq : u ^ 2 * (z : G)⁻¹ ∈ N)
    (hline : ∀ i, ⁅u, x i⁆ ∈ N ∨ ⁅u, x i⁆ * (z : G)⁻¹ ∈ N) :
    Module.finrank (ZMod 2) (ExponentTwoLayerSpace N) ≤
      Module.finrank (ZMod 2) (ExponentTwoLayerSpace R) := by
  classical
  let q := QuotientGroup.mk' (exponentTwoLayer N)
  let C := N.map q
  have hC : C ≤ center (G ⧸ exponentTwoLayer N) := exponentTwoLayer_quotient_central N
  have hC₂ : ∀ a ∈ C, a ^ 2 = 1 := fun _ h => exponentTwoLayer_quotient_square N h
  let c := q (u ^ 2 * (z : G)⁻¹)
  have hc : c ∈ C := mem_map_of_mem q hsq
  have hcz : (q u) ^ 2 = c * q z := by
    change (q u) ^ 2 = q (u ^ 2 * (z : G)⁻¹) * q z
    rw [map_mul, map_inv, map_pow, inv_mul_cancel_right]
  have huz : Commute (q u) (q z) := by
    have h : ⁅(z : G), u⁆ ∈ exponentTwoLayer N :=
      commutator_mem_layer_of_square_lift (z : G) u hsq
    have hmap : q ⁅(z : G), u⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr h
    rw [map_commutatorElement] at hmap
    exact (commutatorElement_eq_one_iff_commute.mp hmap).symm
  have hcoords (i : ι) : q ⁅(z : G), x i⁆ = 1 ∨ q ⁅(z : G), x i⁆ = (q z) ^ 2 := by
    let t := ⁅q u, q (x i)⁆
    have ht : t = q ⁅u, x i⁆ := (map_commutatorElement _ _ _).symm
    have hcentral_pow (b : G ⧸ exponentTwoLayer N) (hb : b ∈ C) :
        (b * q z) ^ 2 = (q z) ^ 2 := by
      have hcb : Commute b (q z) := (mem_center_iff.mp (hC hb) (q z)).symm
      rw [hcb.mul_pow, hC₂ b hb, one_mul]
    have hup : Commute (q u) t ∧ (t ^ 2 = 1 ∨ t ^ 2 = (q z) ^ 2) := by
      rcases hline i with h | h
      · have htC : t ∈ C := ht ▸ mem_map_of_mem q h
        exact ⟨mem_center_iff.mp (hC htC) (q u), Or.inl (hC₂ t htC)⟩
      · let b := q (⁅u, x i⁆ * (z : G)⁻¹)
        have hb : b ∈ C := mem_map_of_mem q h
        have htb : t = b * q z := by
          rw [ht]
          change q ⁅u, x i⁆ = q (⁅u, x i⁆ * (z : G)⁻¹) * q z
          rw [map_mul, map_inv, inv_mul_cancel_right]
        rw [htb]
        have hcb : Commute (q u) b := mem_center_iff.mp (hC hb) (q u)
        exact ⟨hcb.mul_right huz, Or.inr (hcentral_pow b hb)⟩
    have hcomp : ⁅(q u) ^ 2, q (x i)⁆ = t ^ 2 := by
      rw [pow_two, commutatorElement_mul_left_eq_conj_mul]
      change q u * t * (q u)⁻¹ * t = t ^ 2
      rw [hup.1.eq, mul_inv_cancel_right, pow_two]
    have hcomp' : ⁅(q u) ^ 2, q (x i)⁆ = q ⁅(z : G), x i⁆ := by
      rw [hcz, commutatorElement_mul_left_eq_conj_mul, map_commutatorElement]
      have hcomm (a : G ⧸ exponentTwoLayer N) : Commute c a :=
        (mem_center_iff.mp (hC hc) a).symm
      rw [(hcomm (q (x i))).commutator_eq, mul_one, (hcomm ⁅q z, q (x i)⁆).eq, mul_inv_cancel_right]
    rw [← hcomp', hcomp]
    exact hup.2
  have h := exponentTwoLayer_finrank_drop_le_of_relative_generator_cover
    x hx hNR hRN hPhi hindex z hz ({none} : Finset (Option ι)) (by
      intro j
      cases j with
      | none => exact subset_closure ⟨⟨none, by simp⟩, rfl⟩
      | some i =>
        change q ⁅(z : G), x i⁆ ∈ _
        rcases hcoords i with he | he
        · rw [he]
          exact one_mem _
        · rw [he]
          exact subset_closure ⟨⟨none, by simp⟩, map_pow q _ _⟩)
  simp only [Finset.card_singleton] at h
  omega

end Erdos1160

/-- info: 'Erdos1160.exponentTwoLayer_rank_four_growth_le_two_of_square_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exponentTwoLayer_rank_four_growth_le_two_of_square_lifts

/-- info: 'Erdos1160.square_mem_layer_of_frattini_involution_commutator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.square_mem_layer_of_frattini_involution_commutator

/-- info: 'Erdos1160.exponentTwoLayer_growth_le_zero_of_central_line_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exponentTwoLayer_growth_le_zero_of_central_line_square
