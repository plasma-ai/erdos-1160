module

public import Erdos1160.FrattiniCentralizerIndexFour
public import Erdos1160.Order1536RankSixMixedAbelianDoubleAction
public import Erdos1160.RankSixInversionParityNormalize
import all Erdos1160.Order1536RankSixMixedAbelianCyclicAction
import Erdos1160.HigmanThirdLayerRankOneUnion
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Sharper counts for the mixed abelian rank-six Frattini kernel

Passive square parities sharpen the inversion count. The trivial Sylow-three
action on the Frattini subgroup sharpens the index-four weight.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset Subgroup

namespace Erdos1160

local instance mixedTighteningFintype : Fintype MixedAbelianKernelEight :=
  inferInstanceAs (Fintype (ZMod 4 × ZMod 2))
local instance mixedTighteningDecidableEq : DecidableEq MixedAbelianKernelEight :=
  inferInstanceAs (DecidableEq (ZMod 4 × ZMod 2))

private theorem mixedAbelianEight_aut_inversion :
    mixedAbelianEightAut 4 = MulEquiv.inv MixedAbelianKernelEight := by
  apply MulEquiv.ext
  intro z
  exact (by decide +kernel : ∀ a : MixedAbelianKernelEight, mixedAbelianMap 4 a = a⁻¹) z

private theorem inversionChart_standard_of_ordered_words (P : FiniteGrp.{0})
    (h : RankSixOneActiveChart MixedAbelianKernelEight (mixedAbelianEightAut 4) P) :
    RankSixStandardInversionChart P := by
  obtain ⟨S, x, hbij, ha, hp⟩ := h
  let V := Fin 6 → ZMod 2
  let q (i : Fin 6) := (S.rightHom (x i)).toAdd
  let L : V →ₗ[ZMod 2] V := (Pi.basisFun (ZMod 2) (Fin 6)).constr (ZMod 2) q
  have hL (i : Fin 6) : L (Pi.single i 1) = q i := by
    rw [← Pi.basisFun_apply]
    exact Module.Basis.constr_basis _ _ _ _
  have hw (w : List (Fin 6)) :
      L ((w.map (fun i => Pi.single i 1)).sum) = (S.rightHom ((w.map x).prod)).toAdd := by
    induction w with
    | nil => simp
    | cons i w ih =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, map_add, map_mul, hL, ih]
      rfl
  have hs : Function.Surjective L := by
    intro z
    obtain ⟨y, hy⟩ := S.rightHom_surjective (Multiplicative.ofAdd z)
    obtain ⟨⟨a, w⟩, rfl⟩ := hbij.surjective y
    refine ⟨(w.val.map (fun i => Pi.single i 1)).sum, (hw w.val).trans ?_⟩
    change S.rightHom (S.inl a * (w.val.map x).prod) = _ at hy
    rw [map_mul, S.rightHom_inl, one_mul] at hy
    exact congrArg Multiplicative.toAdd hy
  let e : RankSixBinaryQuotient ≃* RankSixBinaryQuotient :=
    (LinearEquiv.ofBijective L ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩).toAddEquiv.toMultiplicative
  let T := remarkExtensionQuotient S e.symm
  have hT (i : Fin 6) : T.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1) := by
    apply e.injective
    change e (e.symm (S.rightHom (x i))) = e (Multiplicative.ofAdd (Pi.single i 1))
    rw [e.apply_symm_apply]
    exact (congrArg Multiplicative.ofAdd (hL i)).symm
  have hact (i : Fin 6) : T.conjAct (x i) = S.conjAct (x i) := by
    rw [remarkExtensionQuotient_conjAct]
  exact ⟨T, x, hT, (hact 0).trans (ha.trans mixedAbelianEight_aut_inversion),
    fun i hi => (hact i).trans (hp i hi)⟩

/-- The raw index-two count with the normalized inversion chart. -/
theorem order512_rank_six_mixed_abelian_frattini_index_two_tight_le :
    gWith RankSixMixedAbelianFrattiniIndexTwo 512 ≤ 412316860416 := by
  let F (i : Fin 2) :=
    if i = 0 then RankSixOneActiveChart MixedAbelianKernelEight (mixedAbelianEightAut 2)
    else RankSixStandardInversionChart
  have h := Higman.gWith_le_sum_of_order_cover F (P := RankSixMixedAbelianFrattiniIndexTwo)
    (n := 512) (fun P hP hr => by
      obtain ⟨i, hchart⟩ := rank_six_mixed_abelian_index_two_chart_cover P hP hr
      fin_cases i
      · exact ⟨0, hchart⟩
      · exact ⟨1, inversionChart_standard_of_ordered_words P hchart⟩)
  refine h.trans ?_
  rw [Fin.sum_univ_two]
  have hs : gWith (F 0) 512 ≤ 2 ^ 37 := rank_six_mixed_abelian_chart_count 1
  have hi : gWith (F 1) 512 ≤ 2 ^ 38 :=
    gWith_rank_six_standard_inversion_le _ _ (fun _ _ hP => hP)
  exact Nat.add_le_add hs hi

/-- The mixed abelian noncentral Frattini count at order 512. -/
theorem order512_rank_six_mixed_abelian_noncentral_frattini_tight_le :
    gWith (fun P => Group.rank P = 6 ∧ Nonempty ((frattini P) ≃* MixedAbelianKernelEight) ∧
      ¬ frattini P ≤ center P) 512 ≤ 2 ^ 39 := by
  let F (i : Fin 2) :=
    if i = 0 then RankSixMixedAbelianFrattiniIndexTwo else RankSixMixedAbelianFrattiniIndexFour
  refine (Higman.gWith_le_sum_of_order_cover F (n := 512) ?_).trans ?_
  · rintro P hP ⟨hr, hK, hn⟩
    rcases rank_six_mixed_abelian_frattini_noncentral_index _ hP hr hK hn with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · rw [Fin.sum_univ_two]
    have h₂ : gWith (F 0) 512 ≤ 412316860416 :=
      order512_rank_six_mixed_abelian_frattini_index_two_tight_le
    have h₄ : gWith (F 1) 512 ≤ 2 ^ 37 := order512_rank_six_mixed_abelian_frattini_index_four_classes_le
    exact (Nat.add_le_add h₂ h₄).trans (by decide +kernel)

private theorem mixed_frattini_le_centralizer {P : FiniteGrp.{0}}
    (h : Nonempty ((frattini P) ≃* MixedAbelianKernelEight)) :
    frattini P ≤ centralizer (frattini P : Set P) := by
  obtain ⟨u⟩ := h
  intro x hx
  apply mem_centralizer_iff.mpr
  intro y hy
  exact congrArg Subtype.val (u.injective (show
    u (⟨y, hy⟩ * ⟨x, hx⟩) = u (⟨x, hx⟩ * ⟨y, hy⟩) by rw [map_mul, map_mul, mul_comm]))

private theorem normal_sylow_two_order1536_rank_six_mixed_abelian_frattini_index_two_tight_le :
    gWith (HasNormalSylowTwoKernel RankSixMixedAbelianFrattiniIndexTwo) 1536 ≤ 2061584302080 := by
  have h := normal_sylow_two_kernel_classes_le_of_sylow_three RankSixMixedAbelianFrattiniIndexTwo
    9 5 (fun P hP hr => by
      let C := centralizer (frattini P : Set P)
      let : C.Characteristic := inferInstance
      let S : Sylow 3 (MulAut P) := default
      have hS := card_sylow_three_mulAut_rank_six_le_nine_of_characteristic_index_two
        (IsPGroup.of_card hP) hr.1 C hr.2.2 (mixed_frattini_le_centralizer hr.2.1) S
      exact ⟨S, (Nat.div_le_div_right (Nat.add_le_add_right hS 1)).trans_eq (by decide)⟩)
  exact h.trans (Nat.mul_le_mul_left 5 order512_rank_six_mixed_abelian_frattini_index_two_tight_le)

private theorem normal_sylow_two_order1536_rank_six_mixed_abelian_frattini_index_four_tight_le :
    gWith (HasNormalSylowTwoKernel RankSixMixedAbelianFrattiniIndexFour) 1536 ≤ 687194767360 := by
  have h := normal_sylow_two_kernel_classes_le_of_sylow_three RankSixMixedAbelianFrattiniIndexFour
    9 5 (fun P hP hr => by
      have hAut : ∃ t : ℕ, Nat.card (MulAut (frattini P)) = 2 ^ t := by
        obtain ⟨u⟩ := hr.2.1
        let e : MulAut (frattini P) ≃ MulAut MixedAbelianKernelEight :=
          { toFun := fun a => (u.symm.trans a).trans u
            invFun := fun a => (u.trans a).trans u.symm
            left_inv := fun a => by
              apply MulEquiv.ext
              intro x
              simp only [MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
            right_inv := fun a => by
              apply MulEquiv.ext
              intro x
              simp only [MulEquiv.trans_apply, MulEquiv.apply_symm_apply] }
        exact ⟨3, (Nat.card_congr e).trans card_mulAut_cyclic_four_times_two⟩
      let S : Sylow 3 (MulAut P) := default
      have hS := card_sylow_three_mulAut_rank_six_le_nine_of_frattini_aut_two_power_index_four
        (IsPGroup.of_card hP) hr.1 (mixed_frattini_le_centralizer hr.2.1) hAut hr.2.2 S
      exact ⟨S, (Nat.div_le_div_right (Nat.add_le_add_right hS 1)).trans_eq (by decide)⟩)
  exact h.trans (Nat.mul_le_mul_left 5 order512_rank_six_mixed_abelian_frattini_index_four_classes_le)

/-- The full mixed abelian noncentral Frattini branch with the sharpened
index-two chart and index-four action weight. -/
theorem normal_sylow_two_order1536_rank_six_mixed_abelian_noncentral_frattini_tight_le :
    gWith (HasNormalSylowTwoKernel (fun P => Group.rank P = 6 ∧
      Nonempty ((frattini P) ≃* MixedAbelianKernelEight) ∧ ¬ frattini P ≤ center P)) 1536 ≤
        2748779069440 := by
  let F (i : Fin 2) :=
    HasNormalSylowTwoKernel
      (if i = 0 then RankSixMixedAbelianFrattiniIndexTwo else RankSixMixedAbelianFrattiniIndexFour)
  refine (Higman.gWith_le_sum_of_order_cover F (n := 1536) ?_).trans ?_
  · rintro G hG ⟨P, hPn, hr, hK, hn⟩
    have hP : Nat.card P = 512 := (sylow_two_order_and_index_of_card_three_mul P (a := 9) hG).1
    rcases rank_six_mixed_abelian_frattini_noncentral_index _ hP hr hK hn with h | h
    · exact ⟨0, P, hPn, by simpa [F] using h⟩
    · exact ⟨1, P, hPn, by simpa [F] using h⟩
  · rw [Fin.sum_univ_two]
    have h₂ : gWith (F 0) 1536 ≤ 2061584302080 :=
      normal_sylow_two_order1536_rank_six_mixed_abelian_frattini_index_two_tight_le
    have h₄ : gWith (F 1) 1536 ≤ 687194767360 :=
      normal_sylow_two_order1536_rank_six_mixed_abelian_frattini_index_four_tight_le
    exact Nat.add_le_add h₂ h₄

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_order1536_rank_six_mixed_abelian_noncentral_frattini_tight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_order1536_rank_six_mixed_abelian_noncentral_frattini_tight_le

/-- info: 'Erdos1160.order512_rank_six_mixed_abelian_noncentral_frattini_tight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_rank_six_mixed_abelian_noncentral_frattini_tight_le
