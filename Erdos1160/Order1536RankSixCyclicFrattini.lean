module

public import Erdos1160.CharacteristicIndexTwoSylowThree
public import Erdos1160.NormalSylowTwoKernelCount
public import Erdos1160.RankSixElementaryCyclicAction
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OrderEightAutomorphismCount
import all Erdos1160.CoupledNormalizedActiveExtension
import all Erdos1160.NormalizedElementaryActiveExtension

/-!
# Cyclic order-eight Frattini kernels at rank six

The three nonidentity automorphisms of the cyclic kernel have different
fixed-point and norm bounds. Applying the appropriate bound to each
automorphism gives the sum of the three chart counts.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset Subgroup

namespace Erdos1160

/-- The cyclic kernel of order eight. -/
abbrev CyclicKernelEight := Multiplicative (ZMod 8)

local instance : Fintype CyclicKernelEight := inferInstanceAs (Fintype (ZMod 8))
local instance : DecidableEq CyclicKernelEight := inferInstanceAs (DecidableEq (ZMod 8))

/-- A rank-six group whose Frattini subgroup is cyclic of order eight and
whose centralizer of that subgroup has index two. -/
def RankSixCyclicFrattiniIndexTwo (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 6 ∧ Nonempty ((frattini P) ≃* CyclicKernelEight) ∧
    (centralizer (frattini P : Set P)).index = 2

private theorem rank_six_cyclic_index_two_chart_cover (P : FiniteGrp.{0}) (hP : Nat.card P = 512)
    (hr : RankSixCyclicFrattiniIndexTwo P) :
    ∃ α : MulAut CyclicKernelEight, α ≠ 1 ∧ RankSixOneActiveChart CyclicKernelEight α P := by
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
  exact ⟨α, hα, T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hT,
    (hact 0).trans hfirst, fun i hi' => (hact i).trans (hrest i hi')⟩

private def cyclicEightUnitMap (i : Fin 4) (x : CyclicKernelEight) : CyclicKernelEight :=
  Multiplicative.ofAdd (((2 * i.val + 1 : ℕ) : ZMod 8) * x.toAdd)

private theorem cyclicEightUnitMap_involutive :
    ∀ (i : Fin 4) (x : CyclicKernelEight), cyclicEightUnitMap i (cyclicEightUnitMap i x) = x := by
  decide +kernel

private def cyclicEightUnitAut (i : Fin 4) : MulAut CyclicKernelEight where
  toFun := cyclicEightUnitMap i
  invFun := cyclicEightUnitMap i
  left_inv := cyclicEightUnitMap_involutive i
  right_inv := cyclicEightUnitMap_involutive i
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    exact mul_add ((2 * i.val + 1 : ℕ) : ZMod 8) x.toAdd y.toAdd

private theorem cyclicEightUnitAut_zero : cyclicEightUnitAut 0 = 1 := by
  apply MulEquiv.ext
  intro x
  exact (by decide +kernel : ∀ z : CyclicKernelEight, cyclicEightUnitMap 0 z = z) x

private theorem cyclicEightUnitAut_sq (i : Fin 4) : cyclicEightUnitAut i ^ 2 = 1 := by
  apply MulEquiv.ext
  intro x
  exact cyclicEightUnitMap_involutive i x

private theorem cyclicEightUnitAut_injective : Function.Injective cyclicEightUnitAut := by
  intro i j h
  let g : CyclicKernelEight := Multiplicative.ofAdd 1
  exact (by decide +kernel : Function.Injective (fun k : Fin 4 => cyclicEightUnitMap k g))
    (congrArg (fun f : MulAut CyclicKernelEight => f g) h)

private theorem cyclicEightUnitAut_surjective : Function.Surjective cyclicEightUnitAut := by
  let : Finite (MulAut CyclicKernelEight) := Finite.of_injective
    (fun α : MulAut CyclicKernelEight => (α : CyclicKernelEight → CyclicKernelEight))
    DFunLike.coe_injective
  exact ((Nat.bijective_iff_injective_and_card cyclicEightUnitAut).mpr
    ⟨cyclicEightUnitAut_injective, (Nat.card_fin 4).trans card_mulAut_cyclic_eight.symm⟩).2

private theorem cyclicEight_card : Nat.card CyclicKernelEight = 8 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private theorem cyclicEightUnitAut_fixed_le (i : Fin 4) (h : i = 1 ∨ i = 3) :
    Nat.card {x : CyclicKernelEight // cyclicEightUnitAut i x = x} ≤ 2 := by
  change Nat.card {x : CyclicKernelEight // cyclicEightUnitMap i x = x} ≤ 2
  rcases h with rfl | rfl <;> rw [Nat.card_eq_fintype_card] <;> decide +kernel

private theorem cyclicEightUnitAut_five_norm_ker_le :
    Nat.card (activeNorm (cyclicEightUnitAut 2)).ker ≤ 2 := by
  change Nat.card {x : CyclicKernelEight // x * cyclicEightUnitMap 2 x = 1} ≤ 2
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private theorem rank_six_cyclic_frattini_chart_count (i : Fin 4) :
    gWith (fun P => i ≠ 0 ∧ RankSixOneActiveChart CyclicKernelEight (cyclicEightUnitAut i) P) 512 ≤
      (![0, 2 ^ 21, 2 ^ 32, 2 ^ 21] : Fin 4 → ℕ) i := by
  let F (j : Fin 4) (P : FiniteGrp.{0}) :=
    j ≠ 0 ∧ RankSixOneActiveChart CyclicKernelEight (cyclicEightUnitAut j) P
  change gWith (F i) 512 ≤ _
  have small (j : Fin 4) (hj : j = 1 ∨ j = 3) :
      gWith (F j) 512 ≤ 2 ^ 21 :=
    gWith_normalized_single_active_six_small_fixed_le _ _ cyclicEight_card _ (cyclicEightUnitAut_sq j)
      (cyclicEightUnitAut_fixed_le j hj) rankSixBinaryQuotient_square (fun _ _ hP => hP.2)
  fin_cases i
  · have hfalse : classesWith (F 0) 512 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨P, ⟨_, h⟩, _⟩
      exact h.1 rfl
    change (classesWith (F 0) 512).ncard ≤ 0
    rw [hfalse, Set.ncard_empty]
  · exact small 1 (Or.inl rfl)
  · have hne : cyclicEightUnitAut 2 ≠ 1 := fun h =>
      (by decide : (2 : Fin 4) ≠ 0) (cyclicEightUnitAut_injective (h.trans cyclicEightUnitAut_zero.symm))
    have h := gWith_coupled_normalized_active_six_lifts_le (F 2) 512 cyclicEight_card
      (cyclicEightUnitAut 2) hne (cyclicEightUnitAut_sq 2) rankSixBinaryQuotient_square
      (fun _ _ hP => hP.2) 1 cyclicEightUnitAut_five_norm_ker_le
    exact h.trans (by decide)
  · exact small 3 (Or.inr rfl)

/-- The three fixed-action chart bounds control the order-512 cyclic Frattini kernels. -/
theorem order512_rank_six_cyclic_frattini_index_two_classes_le :
    gWith RankSixCyclicFrattiniIndexTwo 512 ≤ 4299161600 := by
  let F (i : Fin 4) (P : FiniteGrp.{0}) :=
    i ≠ 0 ∧ RankSixOneActiveChart CyclicKernelEight (cyclicEightUnitAut i) P
  have h := Higman.gWith_le_sum_of_order_cover F (P := RankSixCyclicFrattiniIndexTwo)
    (n := 512) (fun P hP hr => by
      obtain ⟨α, hα, hchart⟩ := rank_six_cyclic_index_two_chart_cover P hP hr
      obtain ⟨i, rfl⟩ := cyclicEightUnitAut_surjective α
      exact ⟨i, fun hi => hα (hi.symm ▸ cyclicEightUnitAut_zero), hchart⟩)
  calc
    _ ≤ ∑ i : Fin 4, gWith (F i) 512 := h
    _ ≤ ∑ i : Fin 4, (![0, 2 ^ 21, 2 ^ 32, 2 ^ 21] : Fin 4 → ℕ) i :=
      Finset.sum_le_sum fun i _ => rank_six_cyclic_frattini_chart_count i
    _ = _ := by decide +kernel

/-- At order 1536, cyclic Frattini subgroups with index-two centralizer give at
most 21,495,808,000 classes in the rank-six normal Sylow two family. -/
theorem normal_sylow_two_order1536_rank_six_cyclic_frattini_index_two_le :
    gWith (HasNormalSylowTwoKernel RankSixCyclicFrattiniIndexTwo) 1536 ≤ 21495808000 := by
  have h := normal_sylow_two_kernel_classes_le_of_sylow_three RankSixCyclicFrattiniIndexTwo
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
  exact h.trans (Nat.mul_le_mul_left 5 order512_rank_six_cyclic_frattini_index_two_classes_le)

end Erdos1160

/-- info: 'Erdos1160.order512_rank_six_cyclic_frattini_index_two_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_rank_six_cyclic_frattini_index_two_classes_le

/-- info: 'Erdos1160.normal_sylow_two_order1536_rank_six_cyclic_frattini_index_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_order1536_rank_six_cyclic_frattini_index_two_le
