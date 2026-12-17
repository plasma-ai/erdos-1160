module

public import Erdos1160.CharacteristicIndexTwoSylowThree
public import Erdos1160.NormalSylowTwoKernelCount
public import Erdos1160.Order1536RankSixMixedAbelianActionRange
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.CoupledNormalizedActiveExtension
import all Erdos1160.NormalizedElementaryActiveExtension
import all Erdos1160.Order1536RankSixMixedAbelianActionRange

/-!
# Mixed abelian order-eight Frattini kernels at rank six

An index-two centralizer gives a single active automorphism. The two
possible involution classes have norm kernels of sizes four and eight.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset Subgroup

namespace Erdos1160

local instance : Fintype MixedAbelianKernelEight := inferInstanceAs (Fintype (ZMod 4 × ZMod 2))
local instance : DecidableEq MixedAbelianKernelEight := inferInstanceAs (DecidableEq (ZMod 4 × ZMod 2))

private theorem mixedAbelianEight_shear_conj :
    MulAut.conj (mixedAbelianEightAut 1) (mixedAbelianEightAut 6) =
      mixedAbelianEightInvolutionRep 1 := by
  apply MulEquiv.ext
  intro z
  rw [MulAut.conj_apply]
  exact (by decide +kernel : ∀ a : MixedAbelianKernelEight,
    mixedAbelianMap 1 (mixedAbelianMap 6 (mixedAbelianMap (mixedAbelianInverseIndex 1) a)) =
      mixedAbelianMap 2 a) z

/-- A rank-six group whose Frattini subgroup is the mixed abelian group of order eight and
whose centralizer of that subgroup has index two. -/
def RankSixMixedAbelianFrattiniIndexTwo (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 6 ∧ Nonempty ((frattini P) ≃* MixedAbelianKernelEight) ∧
    (centralizer (frattini P : Set P)).index = 2

private theorem rank_six_mixed_abelian_index_two_chart_cover (P : FiniteGrp.{0}) (hP : Nat.card P = 512)
    (hr : RankSixMixedAbelianFrattiniIndexTwo P) :
    ∃ i : Fin 2, RankSixOneActiveChart MixedAbelianKernelEight
      (mixedAbelianEightInvolutionRep i.succ) P := by
  obtain ⟨d, ⟨u⟩, hi⟩ := hr
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 9) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* RankSixBinaryQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 6 → ZMod 2)
    rw [← d]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hker : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  let φ := S.quotientActionOfCommKernel
  have hφ : Nat.card φ.range = 2 := by
    change Nat.card S.quotientActionOfCommKernel.range = 2
    rw [card_extension_commKernel_action_range, S.range_inl_eq_ker_rightHom, hker]
    exact hi
  obtain ⟨w, α, hα, _, hfirst, hrest⟩ := exists_single_active_binary_action 5 φ hφ
  choose x hx using fun i : Fin 6 => S.rightHom_surjective (w (Multiplicative.ofAdd (Pi.single i 1)))
  let T := remarkExtensionQuotient S w.symm
  have hT (i : Fin 6) : T.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1) := by
    change w.symm (S.rightHom (x i)) = _
    rw [hx i, w.symm_apply_apply]
  have hact (i : Fin 6) :
      T.conjAct (x i) = φ (w (Multiplicative.ofAdd (Pi.single i 1))) := by
    rw [remarkExtensionQuotient_conjAct, S.conjAct_eq_quotientActionOfCommKernel_comp]
    change φ (S.rightHom (x i)) = _
    rw [hx i]
  have hchart : RankSixOneActiveChart MixedAbelianKernelEight α P :=
    ⟨T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hT,
      (hact 0).trans hfirst, fun i hi' => (hact i).trans (hrest i hi')⟩
  obtain ⟨i, hi, hai⟩ := mixed_abelian_frattini_rank_six_action_indices hp S hker (x 0)
  have ha : α = mixedAbelianEightAut i := by
    rw [← hfirst, ← hact 0, remarkExtensionQuotient_conjAct]
    exact hai
  rcases hi with rfl | rfl | rfl | rfl
  · exact (hα (ha.trans mixedAbelianEightAut_zero)).elim
  · refine ⟨0, ?_⟩
    change RankSixOneActiveChart MixedAbelianKernelEight (mixedAbelianEightAut 2) P
    rwa [← ha]
  · refine ⟨1, ?_⟩
    change RankSixOneActiveChart MixedAbelianKernelEight (mixedAbelianEightAut 4) P
    rwa [← ha]
  · have hc := rankSixOneActiveChart_conj (mixedAbelianEightAut 1) hchart
    rw [ha, mixedAbelianEight_shear_conj] at hc
    exact ⟨0, hc⟩

private theorem mixedAbelianEight_card : Nat.card MixedAbelianKernelEight = 8 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

private theorem rank_six_mixed_abelian_chart_count (i : Fin 3) :
    gWith (RankSixOneActiveChart MixedAbelianKernelEight (mixedAbelianEightInvolutionRep i)) 512 ≤
      (![2 ^ 37, 2 ^ 37, 2 ^ 42] : Fin 3 → ℕ) i := by
  let α := mixedAbelianEightInvolutionRep i
  let r := (![2, 2, 4] : Fin 3 → ℕ) i
  have hn : Nat.card (activeNorm α).ker = (![4, 4, 8] : Fin 3 → ℕ) i :=
    mixedAbelianEightInvolutionRep_norm_card i
  have hker : Nat.card (activeNorm α).ker ≤ 2 * r := by
    rw [hn]
    fin_cases i <;> decide +kernel
  have h := gWith_coupled_normalized_active_six_lifts_le
    (RankSixOneActiveChart MixedAbelianKernelEight α) 512 mixedAbelianEight_card α
    (mixedAbelianEightInvolutionRep_ne_one i) (mixedAbelianEightInvolutionRep_sq i)
    rankSixBinaryQuotient_square (fun _ _ hP => hP) r hker
  refine h.trans ?_
  fin_cases i <;> decide +kernel

/-- The two allowed involution classes count the index-two mixed abelian branch. -/
theorem order512_rank_six_mixed_abelian_frattini_index_two_classes_le :
    gWith RankSixMixedAbelianFrattiniIndexTwo 512 ≤ 4535485464576 := by
  let F (i : Fin 2) := RankSixOneActiveChart MixedAbelianKernelEight
    (mixedAbelianEightInvolutionRep i.succ)
  have h := Higman.gWith_le_sum_of_order_cover F (P := RankSixMixedAbelianFrattiniIndexTwo)
    (n := 512) rank_six_mixed_abelian_index_two_chart_cover
  calc
    _ ≤ ∑ i : Fin 2, gWith (F i) 512 := h
    _ ≤ ∑ i : Fin 2, (![2 ^ 37, 2 ^ 37, 2 ^ 42] : Fin 3 → ℕ) i.succ :=
      Finset.sum_le_sum fun i _ => rank_six_mixed_abelian_chart_count i.succ
    _ = _ := by decide +kernel

/-- A Sylow-three action count transfers the mixed-kernel bound to order 1536. -/
theorem normal_sylow_two_order1536_rank_six_mixed_abelian_frattini_index_two_le :
    gWith (HasNormalSylowTwoKernel RankSixMixedAbelianFrattiniIndexTwo) 1536 ≤ 22677427322880 := by
  have h := normal_sylow_two_kernel_classes_le_of_sylow_three RankSixMixedAbelianFrattiniIndexTwo
    9 5 (fun P hP hr => by
      let C := centralizer (frattini P : Set P)
      let : C.Characteristic := inferInstance
      have hΦ : frattini P ≤ C := by
        obtain ⟨u⟩ := hr.2.1
        intro x hx
        apply mem_centralizer_iff.mpr
        intro y hy
        exact congrArg Subtype.val (u.injective (show
          u (⟨y, hy⟩ * ⟨x, hx⟩) = u (⟨x, hx⟩ * ⟨y, hy⟩) by
            rw [map_mul, map_mul, mul_comm]))
      let S : Sylow 3 (MulAut P) := default
      have hS := card_sylow_three_mulAut_rank_six_le_nine_of_characteristic_index_two
        (IsPGroup.of_card hP) hr.1 C hr.2.2 hΦ S
      exact ⟨S, (Nat.div_le_div_right (Nat.add_le_add_right hS 1)).trans_eq (by decide)⟩)
  exact h.trans (Nat.mul_le_mul_left 5 order512_rank_six_mixed_abelian_frattini_index_two_classes_le)

end Erdos1160

/-- info: 'Erdos1160.order512_rank_six_mixed_abelian_frattini_index_two_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_rank_six_mixed_abelian_frattini_index_two_classes_le

/-- info: 'Erdos1160.normal_sylow_two_order1536_rank_six_mixed_abelian_frattini_index_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_order1536_rank_six_mixed_abelian_frattini_index_two_le
