module

public import Erdos1160.HigmanThirdLayerChart

/-!
# The central generator of a rank-five order-128 chart

Without the central generator, the remaining six lifts still satisfy binary
triangular relations and can generate at most 64 elements.
-/

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

/-- A rank-five order-128 chart uses its central generator nontrivially. -/
theorem thirdLayerChart_rankFive_z_ne_one {G : Type*} [Group G] [Finite G]
    {c : ThirdLayerRelatorData 5 1} (H : ThirdLayerChart c G)
    (hcard : Nat.card G = 128) : H.z ≠ 1 := by
  intro hz
  let v : Fin 6 → G := Fin.cons (H.y 0) H.x
  let S := closure (Set.range v)
  have hv (i : Fin 6) : v i ∈ S := subset_closure (Set.mem_range_self i)
  have hgen : S = ⊤ := by
    apply top_unique
    rw [← H.generators, closure_le]
    rintro _ ⟨i, rfl⟩
    refine Fin.addCases ?_ ?_ i
    · refine Fin.cases ?_ ?_
      · change H.z ∈ S
        exact hz.symm ▸ S.one_mem
      · intro j
        have hj : j = 0 := Subsingleton.elim _ _
        subst j
        change H.y 0 ∈ S
        exact hv 0
    · intro j
      simpa [thirdLayerGenerators, v] using hv j.succ
  have hp : generatorPrefix v 6 = S := by
    change closure (v '' {j | j.val < 6}) = closure (Set.range v)
    rw [show {j : Fin 6 | j.val < 6} = Set.univ from Set.eq_univ_of_forall Fin.isLt,
      Set.image_univ]
  have hword (i : Fin 5) (w : ThirdLayerCoordinate 1) :
      thirdLayerWord H.z H.y w ∈ generatorPrefix v i.succ.val := by
    have hy : H.y 0 ∈ generatorPrefix v i.succ.val :=
      mem_generatorPrefix v 0 (Nat.succ_pos i.val)
    simpa [thirdLayerWord, bitWord, hz] using
      (generatorPrefix v i.succ.val).pow_mem hy (w.1 0).val
  have hsq (j : Fin 6) : v j ^ 2 ∈ generatorPrefix v j.val := by
    refine Fin.cases ?_ ?_ j
    · change H.y 0 ^ 2 ∈ generatorPrefix v 0
      rw [H.lower_square, hz, one_pow]
      exact (generatorPrefix v 0).one_mem
    · intro j
      change H.x j ^ 2 ∈ generatorPrefix v j.succ.val
      rw [H.upper_square]
      exact hword j _
  have hcomm (a b : Fin 6) (h : b < a) :
      ⁅v a, v b⁆ ∈ generatorPrefix v a.val := by
    revert h
    refine Fin.cases ?_ ?_ a
    · intro h
      exact (not_lt_of_ge (Fin.zero_le b) h).elim
    · intro i
      refine Fin.cases ?_ ?_ b
      · intro _
        change ⁅H.x i, H.y 0⁆ ∈ generatorPrefix v i.succ.val
        rw [H.action_eq, hz, one_pow]
        exact (generatorPrefix v i.succ.val).one_mem
      · intro j hj
        change ⁅H.x i, H.x j⁆ ∈ generatorPrefix v i.succ.val
        have hji : j < i := Fin.succ_lt_succ_iff.mp hj
        let p : Idx 5 := ⟨(j, i), hji.le⟩
        have hw := H.upper_comm p hji
        change ⁅H.x j, H.x i⁆ = thirdLayerWord H.z H.y (c.coeff p) at hw
        rw [← commutatorElement_inv (H.x j) (H.x i), hw]
        exact (generatorPrefix v i.succ.val).inv_mem (hword i _)
  have ht := card_generatorPrefix_le v 6 le_rfl hsq hcomm
  rw [hp, hgen, Nat.card_congr (Subgroup.topEquiv.toEquiv), hcard] at ht
  omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.thirdLayerChart_rankFive_z_ne_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.thirdLayerChart_rankFive_z_ne_one
