module

public import Erdos1160.RankFiveMixedAbelianCharts
import all Erdos1160.RankFiveMixedAbelianCharts
import all Erdos1160.Order1536RankSixMixedAbelianActionRange
import all Erdos1160.Order1536RankSixMixedAbelianCyclicAction
import all Erdos1160.Order1536RankSixMixedAbelianDoubleAction
import all Erdos1160.NormalizedElementaryActiveExtension
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Counting the mixed noncentral Frattini group at order 256

The two possible nontrivial action images yield either one active lift or
two active lifts over the abelian Frattini subgroup of type four times two.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset Subgroup

namespace Erdos1160

local instance mixedFiveCoverFintype : Fintype MixedAbelianKernelEight :=
  inferInstanceAs (Fintype (ZMod 4 × ZMod 2))
local instance mixedFiveCoverDecidableEq : DecidableEq MixedAbelianKernelEight :=
  inferInstanceAs (DecidableEq (ZMod 4 × ZMod 2))

private def RankFiveMixedAbelianFrattiniIndexTwo (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ Nonempty ((frattini P) ≃* MixedAbelianKernelEight) ∧
    (centralizer (frattini P : Set P)).index = 2

private def RankFiveMixedAbelianFrattiniIndexFour (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ Nonempty ((frattini P) ≃* MixedAbelianKernelEight) ∧
    (centralizer (frattini P : Set P)).index = 4

private def RankFiveMixedOneActiveChart (N : Type) [CommGroup N] (α : MulAut N)
    (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N P RankFiveMixedBinaryQuotient) (x : Fin 5 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧
    S.conjAct (x 0) = α ∧ ∀ i ≠ 0, S.conjAct (x i) = 1

private theorem rankFiveMixedOneActiveChart_conj {N : Type} [CommGroup N] {P : FiniteGrp.{0}} {α : MulAut N}
    (e : MulAut N) (h : RankFiveMixedOneActiveChart N α P) :
    RankFiveMixedOneActiveChart N (MulAut.conj e α) P := by
  obtain ⟨S, x, hword, ha, hp⟩ := h
  let T := changeKernel e.symm S
  let w : N × OrderedExtensionWords (Fin 5) ≃ N × OrderedExtensionWords (Fin 5) :=
    Equiv.prodCongr e.symm.toEquiv (Equiv.refl _)
  have htw : Function.Bijective (elementaryExtensionWord T x) :=
    show Function.Bijective ((elementaryExtensionWord S x) ∘ w) from hword.comp w.bijective
  have hact (p : P) : T.conjAct p = MulAut.conj e (S.conjAct p) := by
    ext a
    apply T.inl_injective
    rw [T.inl_conjAct_comm]
    change p * S.inl (e.symm a) * p⁻¹ = S.inl (e.symm ((MulAut.conj e) (S.conjAct p) a))
    simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply, e.symm_apply_apply]
    exact (S.inl_conjAct_comm (e := p) (n := e.symm a)).symm
  exact ⟨T, x, htw, (hact (x 0)).trans (congrArg (MulAut.conj e) ha), fun i hi => by
    rw [hact, hp i hi, map_one]⟩

private theorem rank_five_mixed_abelian_index_two_chart_cover (P : FiniteGrp.{0}) (hP : Nat.card P = 256)
    (hr : RankFiveMixedAbelianFrattiniIndexTwo P) :
    ∃ i : Fin 2, RankFiveMixedOneActiveChart MixedAbelianKernelEight
      (mixedAbelianEightInvolutionRep i.succ) P := by
  obtain ⟨d, ⟨u⟩, hi⟩ := hr
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 8) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* RankFiveMixedBinaryQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 5 → ZMod 2)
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
  obtain ⟨w, α, hα, _, hfirst, hrest⟩ := exists_single_active_binary_action 4 φ hφ
  choose x hx using fun i : Fin 5 => S.rightHom_surjective (w (Multiplicative.ofAdd (Pi.single i 1)))
  let T := remarkExtensionQuotient S w.symm
  have hT (i : Fin 5) : T.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1) := by
    change w.symm (S.rightHom (x i)) = _
    rw [hx i, w.symm_apply_apply]
  have hact (i : Fin 5) :
      T.conjAct (x i) = φ (w (Multiplicative.ofAdd (Pi.single i 1))) := by
    rw [remarkExtensionQuotient_conjAct, S.conjAct_eq_quotientActionOfCommKernel_comp]
    change φ (S.rightHom (x i)) = _
    rw [hx i]
  have hchart : RankFiveMixedOneActiveChart MixedAbelianKernelEight α P :=
    ⟨T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hT,
      (hact 0).trans hfirst, fun i hi' => (hact i).trans (hrest i hi')⟩
  obtain ⟨i, hi, hai⟩ := mixed_abelian_frattini_rank_five_action_indices hp S hker (x 0)
  have ha : α = mixedAbelianEightAut i := by
    rw [← hfirst, ← hact 0, remarkExtensionQuotient_conjAct]
    exact hai
  rcases hi with rfl | rfl | rfl | rfl
  · exact (hα (ha.trans mixedAbelianEightAut_zero)).elim
  · refine ⟨0, ?_⟩
    change RankFiveMixedOneActiveChart MixedAbelianKernelEight (mixedAbelianEightAut 2) P
    rwa [← ha]
  · refine ⟨1, ?_⟩
    change RankFiveMixedOneActiveChart MixedAbelianKernelEight (mixedAbelianEightAut 4) P
    rwa [← ha]
  · have hc := rankFiveMixedOneActiveChart_conj (mixedAbelianEightAut 1) hchart
    rw [ha, mixedAbelianEight_shear_conj] at hc
    exact ⟨0, hc⟩

private theorem mixedAbelianEight_rank_five_card : Nat.card MixedAbelianKernelEight = 8 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]

private theorem rank_five_mixed_abelian_chart_count (i : Fin 3) :
    gWith (RankFiveMixedOneActiveChart MixedAbelianKernelEight (mixedAbelianEightInvolutionRep i)) 256 ≤
      (![2 ^ 26, 2 ^ 26, 2 ^ 30] : Fin 3 → ℕ) i := by
  let α := mixedAbelianEightInvolutionRep i
  let r := (![2, 2, 4] : Fin 3 → ℕ) i
  have hn : Nat.card (activeNorm α).ker = (![4, 4, 8] : Fin 3 → ℕ) i :=
    mixedAbelianEightInvolutionRep_norm_card i
  have hker : Nat.card (activeNorm α).ker ≤ 2 * r := by
    rw [hn]
    fin_cases i <;> decide +kernel
  have h := gWith_coupled_normalized_active_five_lifts_le
    (RankFiveMixedOneActiveChart MixedAbelianKernelEight α) 256 mixedAbelianEight_rank_five_card α
    (mixedAbelianEightInvolutionRep_ne_one i) (mixedAbelianEightInvolutionRep_sq i)
    rankFiveMixedBinaryQuotient_square (fun _ _ hP => hP) r hker
  refine h.trans ?_
  fin_cases i <;> decide +kernel

private theorem mixedAbelianAction_rank_five_range_le {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (S : GroupExtension MixedAbelianKernelEight P RankFiveMixedBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) :
    S.quotientActionOfCommKernel.range ≤ mixedAbelianImage.range := by
  rintro _ ⟨q, rfl⟩
  obtain ⟨x, hx⟩ := S.rightHom_surjective q
  obtain ⟨i, hi, ha⟩ := mixed_abelian_frattini_rank_five_action_indices hp S hS x
  rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx] at ha
  rw [ha]
  rcases hi with rfl | rfl | rfl | rfl
  · exact ⟨Multiplicative.ofAdd (0, 0), rfl⟩
  · exact ⟨Multiplicative.ofAdd (0, 1), rfl⟩
  · exact ⟨Multiplicative.ofAdd (1, 0), rfl⟩
  · exact ⟨Multiplicative.ofAdd (1, 1), rfl⟩

private abbrev mixedFiveBasis (i : Fin 5) : RankFiveMixedBinaryQuotient :=
  Multiplicative.ofAdd (Pi.single i 1)

private theorem mixedAbelianAction_rank_five_coordinates {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (S : GroupExtension MixedAbelianKernelEight P RankFiveMixedBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) (hφ : Nat.card S.quotientActionOfCommKernel.range = 4) :
    ∃ e : RankFiveMixedBinaryQuotient ≃* RankFiveMixedBinaryQuotient,
      S.quotientActionOfCommKernel (e (mixedFiveBasis 0)) = mixedAbelianEightAut 4 ∧
      S.quotientActionOfCommKernel (e (mixedFiveBasis 1)) = mixedAbelianEightAut 2 ∧
      ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → S.quotientActionOfCommKernel (e (mixedFiveBasis i)) = 1 := by
  let : Finite (MulAut MixedAbelianKernelEight) := Finite.of_injective
    (fun a : MulAut MixedAbelianKernelEight => (a : MixedAbelianKernelEight → MixedAbelianKernelEight))
    DFunLike.coe_injective
  let φ := S.quotientActionOfCommKernel
  have heq : φ.range = mixedAbelianImage.range :=
    Subgroup.eq_of_le_of_card_ge (mixedAbelianAction_rank_five_range_le hp S hS)
      (mixedAbelianImage_card.trans hφ.symm).le
  let e := MonoidHom.ofInjective mixedAbelianImage_injective
  let c : Multiplicative (Fin 2 → ZMod 2) ≃* BinaryPair :=
    (LinearEquiv.finTwoArrow (ZMod 2) (ZMod 2)).toAddEquiv.toMultiplicative
  let k := (MulEquiv.subgroupCongr heq).trans (e.symm.trans c.symm)
  obtain ⟨hr, w, hw⟩ := exists_binary_action_coordinates φ k
  have hback (a : φ.range) : mixedAbelianImage (c (k a)) = a.val := by
    change mixedAbelianImage (c (c.symm (e.symm (MulEquiv.subgroupCongr heq a)))) = _
    rw [c.apply_symm_apply]
    exact congrArg Subtype.val (e.apply_symm_apply _)
  have hread (i : Fin 5) : φ (w (mixedFiveBasis i)) =
      mixedAbelianImage (c (Multiplicative.ofAdd
        (fun j : Fin 2 => (Pi.single i (1 : ZMod 2) : Fin 5 → ZMod 2) (Fin.castLE hr j)))) := by
    have hcoordinates : k (φ.rangeRestrict (w (mixedFiveBasis i))) =
        Multiplicative.ofAdd
          (fun j : Fin 2 => (Pi.single i (1 : ZMod 2) : Fin 5 → ZMod 2) (Fin.castLE hr j)) :=
      Multiplicative.toAdd.injective (funext (hw (Pi.single i 1)))
    exact (hback (φ.rangeRestrict (w (mixedFiveBasis i)))).symm.trans
      (congrArg (fun q => mixedAbelianImage (c q)) hcoordinates)
  refine ⟨w, ?_, ?_, fun i hi0 hi1 => ?_⟩
  · rw [hread]
    rfl
  · rw [hread]
    rfl
  · have hzero :
        (fun j : Fin 2 => (Pi.single i (1 : ZMod 2) : Fin 5 → ZMod 2) (Fin.castLE hr j)) = 0 := by
      funext j
      apply Pi.single_eq_of_ne
      intro hj
      have h := congrArg Fin.val hj
      change j.val = i.val at h
      omega
    rw [hread, hzero]
    change mixedAbelianImage (c 1) = 1
    rw [map_one, map_one]

private theorem rank_five_mixed_abelian_index_four_chart_cover (P : FiniteGrp.{0}) (hP : Nat.card P = 256)
    (hr : RankFiveMixedAbelianFrattiniIndexFour P) :
    ∃ (S : GroupExtension MixedAbelianKernelEight P RankFiveMixedBinaryQuotient) (x : Fin 5 → P),
      Function.Bijective (elementaryExtensionWord S x) ∧
      S.conjAct (x 0) = mixedAbelianEightAut 4 ∧ S.conjAct (x 1) = mixedAbelianEightAut 2 ∧
      ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → S.conjAct (x i) = 1 := by
  obtain ⟨d, ⟨u⟩, hi⟩ := hr
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 8) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* RankFiveMixedBinaryQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 5 → ZMod 2)
    rw [← d]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hker : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  have hφ : Nat.card S.quotientActionOfCommKernel.range = 4 := by
    rw [card_extension_commKernel_action_range, S.range_inl_eq_ker_rightHom, hker]
    exact hi
  obtain ⟨w, hfirst, hsecond, hrest⟩ := mixedAbelianAction_rank_five_coordinates hp S hker hφ
  choose x hx using fun i : Fin 5 => S.rightHom_surjective (w (mixedFiveBasis i))
  let T := remarkExtensionQuotient S w.symm
  have hT (i : Fin 5) : T.rightHom (x i) = mixedFiveBasis i := by
    change w.symm (S.rightHom (x i)) = _
    rw [hx i, w.symm_apply_apply]
  have hact (i : Fin 5) : T.conjAct (x i) = S.quotientActionOfCommKernel (w (mixedFiveBasis i)) := by
    rw [remarkExtensionQuotient_conjAct, S.conjAct_eq_quotientActionOfCommKernel_comp,
      MonoidHom.comp_apply, hx i]
  exact ⟨T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hT,
    (hact 0).trans hfirst, (hact 1).trans hsecond, fun i hi0 hi1 => (hact i).trans (hrest i hi0 hi1)⟩

/-- The index-four mixed abelian Frattini branch at order 256. -/
private theorem order256_rank_five_mixed_abelian_frattini_index_four_classes_le :
    gWith RankFiveMixedAbelianFrattiniIndexFour 256 ≤ 2 ^ 28 :=
  gWith_normalized_mixed_abelian_two_active_five_lifts_le _ _
    rank_five_mixed_abelian_index_four_chart_cover

/-- Every noncentral mixed abelian Frattini kernel has index-two or
index-four centralizer. -/
private theorem rank_five_mixed_abelian_frattini_noncentral_index (P : FiniteGrp.{0})
    (hP : Nat.card P = 256) (hr : Group.rank P = 5)
    (hK : Nonempty ((frattini P) ≃* MixedAbelianKernelEight)) (hn : ¬ frattini P ≤ center P) :
    RankFiveMixedAbelianFrattiniIndexTwo P ∨ RankFiveMixedAbelianFrattiniIndexFour P := by
  obtain ⟨u⟩ := hK
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 8) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* RankFiveMixedBinaryQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 5 → ZMod 2)
    rw [← hr]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hS : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  let C := centralizer (frattini P : Set P)
  have hdiv : Nat.card S.quotientActionOfCommKernel.range ∣ 4 := by
    have hd := Subgroup.card_dvd_of_le (mixedAbelianAction_rank_five_range_le hp S hS)
    rwa [mixedAbelianImage_card] at hd
  rw [card_extension_commKernel_action_range, S.range_inl_eq_ker_rightHom, hS] at hdiv
  change C.index ∣ 4 at hdiv
  have hproper : C ≠ ⊤ := by
    intro he
    apply hn
    intro x hx
    apply mem_center_iff.mpr
    intro y
    have hy : y ∈ C := he ▸ Subgroup.mem_top _
    exact (mem_centralizer_iff.mp hy x hx).symm
  have hnonone := Subgroup.one_lt_index_of_ne_top hproper
  have hcases : C.index = 2 ∨ C.index = 4 := by
    obtain ⟨k, hk, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show C.index ∣ 2 ^ 2 from hdiv)
    interval_cases k <;> simp_all
  exact hcases.imp (fun h => ⟨hr, ⟨u⟩, h⟩) (fun h => ⟨hr, ⟨u⟩, h⟩)

private theorem order256_rank_five_mixed_abelian_frattini_index_two_classes_le :
    gWith RankFiveMixedAbelianFrattiniIndexTwo 256 ≤ 2 ^ 26 + 2 ^ 30 := by
  let F (i : Fin 2) := RankFiveMixedOneActiveChart MixedAbelianKernelEight
    (mixedAbelianEightInvolutionRep i.succ)
  have hcover := Higman.gWith_le_sum_of_order_cover F (n := 256)
    (P := RankFiveMixedAbelianFrattiniIndexTwo) rank_five_mixed_abelian_index_two_chart_cover
  rw [Fin.sum_univ_two] at hcover
  exact hcover.trans (Nat.add_le_add (rank_five_mixed_abelian_chart_count 1)
    (rank_five_mixed_abelian_chart_count 2))

/-- The mixed abelian noncentral Frattini subgroup of order eight contributes
at most `2 ^ 26 + 2 ^ 30 + 2 ^ 28` rank-five classes at order 256. -/
theorem order256_rank_five_mixed_abelian_noncentral_frattini_le :
    gWith (fun P => Group.rank P = 5 ∧ Nonempty ((frattini P) ≃* MixedAbelianKernelEight) ∧
      ¬ frattini P ≤ center P) 256 ≤ 2 ^ 26 + 2 ^ 30 + 2 ^ 28 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![RankFiveMixedAbelianFrattiniIndexTwo, RankFiveMixedAbelianFrattiniIndexFour]
  refine (Higman.gWith_le_sum_of_order_cover F (n := 256) ?_).trans ?_
  · rintro P hP ⟨hr, hΦ, hn⟩
    rcases rank_five_mixed_abelian_frattini_noncentral_index P hP hr hΦ hn with h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · rw [Fin.sum_univ_two]
    exact Nat.add_le_add order256_rank_five_mixed_abelian_frattini_index_two_classes_le
      order256_rank_five_mixed_abelian_frattini_index_four_classes_le

/-- info: 'Erdos1160.order256_rank_five_mixed_abelian_noncentral_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms order256_rank_five_mixed_abelian_noncentral_frattini_le

end Erdos1160
