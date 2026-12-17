module

public import Erdos1160.EightFourActionImage
public import Erdos1160.EightFourActionTransitions
public import Erdos1160.FrattiniElementaryFourQuotientAction
import Erdos1160.BinaryActionFour
import Erdos1160.ElementaryBinaryWordChart
import Erdos1160.RankSevenFrattiniAction
import all Erdos1160.EightFourActionTable
import all Erdos1160.EightFourActionImage
import all Erdos1160.EightFourActionTransitions
import all Erdos1160.EightFourAutomorphisms

/-!
# Marked actions over the cyclic eight times cyclic four Frattini kernel

Actions on actual kernels fix the quotient by squares, so their elementary
images have one of the checked coordinate markings.
-/

@[expose] public section

open CategoryTheory Finset GroupExtension Subgroup

namespace Erdos1160

local instance : Fintype EightFourKernel := inferInstanceAs (Fintype (ZMod 8 × ZMod 4))
local instance : DecidableEq EightFourKernel := inferInstanceAs (DecidableEq (ZMod 8 × ZMod 4))

private local instance eightFourChartParityFintype : Fintype Parity :=
  inferInstanceAs (Fintype (ZMod 2 × ZMod 2))
private local instance eightFourChartParityDecidableEq : DecidableEq Parity :=
  inferInstanceAs (DecidableEq (ZMod 2 × ZMod 2))

attribute [local irreducible] eightFourAut

private theorem elementary_index_image_cover (H : Subgroup (MulAut EightFourKernel))
    (hsq : ∀ a ∈ H, a ^ 2 = 1) :
    ∃ r, ∀ i, i ∈ rowIndices r ↔ eightFourAut i ∈ H := by
  classical
  have hinv (a : MulAut EightFourKernel) (ha : a ∈ H) : a⁻¹ = a :=
    inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hsq a ha)
  have hcomm (a b : MulAut EightFourKernel) (ha : a ∈ H) (hb : b ∈ H) : a * b = b * a := by
    calc
      a * b = (a * b)⁻¹ := (hinv _ (H.mul_mem ha hb)).symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev _ _
      _ = b * a := by rw [hinv b hb, hinv a ha]
  let t := (Finset.univ : Finset Index).filter fun i => eightFourAut i ∈ H
  have hcover (s : Finset Index) (hs : s ⊆ t) :
      ∃ r, s ⊆ rowIndices r ∧ rowIndices r ⊆ t := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, Finset.empty_subset _, ?_⟩
      intro i hi
      rw [rowIndices_zero, Finset.mem_singleton] at hi
      subst i
      simp [t, eightFourAut_zero]
    | @insert a s ha ih =>
      have hat : a ∈ t := hs (Finset.mem_insert_self _ _)
      have haH : eightFourAut a ∈ H := (Finset.mem_filter.mp hat).2
      obtain ⟨r, hr, ht⟩ := ih ((Finset.subset_insert _ _).trans hs)
      by_cases hab : a ∈ rowIndices r
      · exact ⟨r, Finset.insert_subset hab hr, ht⟩
      have ha2 : eightFourIndexMul a a = 0 := eightFourAut_injective (by
        rw [eightFourAut_mul, eightFourAut_zero, ← pow_two, hsq _ haH])
      have habComm (b : Index) (hb : b ∈ rowIndices r) :
          eightFourIndexMul a b = eightFourIndexMul b a := eightFourAut_injective (by
        rw [eightFourAut_mul, eightFourAut_mul, hcomm _ _ haH (Finset.mem_filter.mp (ht hb)).2])
      refine ⟨adjoinIndex r a, ?_, ?_⟩
      · rw [adjoinIndex_indices r a hab ha2 habComm]
        apply Finset.insert_subset
        · have h0 : eightFourAut (eightFourIndexMul a 0) = eightFourAut a := by
            rw [eightFourAut_mul, eightFourAut_zero, mul_one]
          have hm := Finset.mem_image_of_mem (eightFourIndexMul a) (rowIndices_mem_zero r)
          rw [eightFourAut_injective h0] at hm
          exact Finset.mem_union_right _ hm
        · exact hr.trans Finset.subset_union_left
      · rw [adjoinIndex_indices r a hab ha2 habComm]
        intro b hb
        rcases Finset.mem_union.mp hb with hb | hb
        · exact ht hb
        · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [eightFourAut_mul]
          exact H.mul_mem haH (Finset.mem_filter.mp (ht hj)).2
  obtain ⟨r, hr, ht⟩ := hcover t le_rfl
  exact ⟨r, fun i => ⟨fun hi => (Finset.mem_filter.mp (ht hi)).2,
    fun hi => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)⟩⟩

private def rowHom (r : Row) : RowDomain r →* MulAut EightFourKernel where
  toFun v := eightFourAut (rowValue r v)
  map_one' := by
    change eightFourAut (rowValue r 1) = 1
    rw [rowValue_one, eightFourAut_zero]
  map_mul' v w := by
    change eightFourAut (rowValue r (v * w)) = eightFourAut (rowValue r v) * eightFourAut (rowValue r w)
    rw [rowValue_mul, eightFourAut_mul]

private theorem rowHom_apply (r : Row) (v : RowDomain r) :
    rowHom r v = eightFourAut (rowValue r v) := rfl

private theorem rowHom_injective (r : Row) : Function.Injective (rowHom r) := by
  intro v w h
  rw [rowHom_apply, rowHom_apply] at h
  exact rowValue_injective r (eightFourAut_injective h)

private theorem eightFour_action_coordinates {P : Type} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (S : GroupExtension EightFourKernel P RankFiveMixedBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) :
    ∃ (r : Row) (w : RankFiveMixedBinaryQuotient ≃* RankFiveMixedBinaryQuotient),
    ∀ i : Fin 5, S.quotientActionOfCommKernel (w (Multiplicative.ofAdd (Pi.single i 1))) =
      eightFourAut (eightFourRowBasis r i) := by
  classical
  let φ := S.quotientActionOfCommKernel
  have hΦ : S.inl.range = frattini P := S.range_inl_eq_ker_rightHom.trans hS
  have hfixed (g : P) (n : EightFourKernel) : eightFourParity (S.conjAct g n) = eightFourParity n := by
    apply frattini_extension_fixes_elementary_four_quotient S hp hΦ eightFourParity
      eightFourParity_surjective
    · rw [Nat.card_eq_fintype_card]
      decide +kernel
    · decide +kernel
    · intro x z hz
      obtain ⟨a, rfl⟩ := (eightFourParity_kernel z).mp hz
      exact (eightFourParity_kernel _).mpr ⟨S.conjAct x a, (map_pow _ _ _).symm⟩
  have hrep (a : MulAut EightFourKernel) (ha : a ∈ φ.range) : ∃ i, eightFourAut i = a := by
    obtain ⟨q, rfl⟩ := ha
    obtain ⟨g, hg⟩ := S.rightHom_surjective q
    apply eightFourAut_cover
    intro z
    have hx := hfixed g z
    rwa [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hg] at hx
  have hsq (a : MulAut EightFourKernel) (ha : a ∈ φ.range) : a ^ 2 = 1 := by
    obtain ⟨q, rfl⟩ := ha
    rw [← map_pow, rankFiveMixedBinaryQuotient_square, map_one]
  obtain ⟨r, hr⟩ := elementary_index_image_cover φ.range hsq
  have hEq : φ.range = (rowHom r).range := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, hi⟩ := hrep a ha
      have hiH : eightFourAut i ∈ φ.range := by rwa [hi]
      obtain ⟨v, hv⟩ := (mem_rowIndices_iff r i).mp ((hr i).mpr hiH)
      exact ⟨v, (rowHom_apply r v).trans ((congrArg eightFourAut hv).trans hi)⟩
    · rintro ⟨v, rfl⟩
      rw [rowHom_apply]
      exact (hr _).mp ((mem_rowIndices_iff r _).mpr ⟨v, rfl⟩)
  let e : RowDomain r ≃* (rowHom r).range := MonoidHom.ofInjective (rowHom_injective r)
  let k : φ.range ≃* RowDomain r := (MulEquiv.subgroupCongr hEq).trans e.symm
  obtain ⟨hDim, w, hw⟩ := exists_binary_action_coordinates φ k
  refine ⟨r, w, fun i => ?_⟩
  let q := φ.rangeRestrict (w (Multiplicative.ofAdd (Pi.single i 1)))
  have hq : k q = Multiplicative.ofAdd
      (fun l : Fin (rowRank r) => (Pi.single i (1 : ZMod 2) : Fin 5 → ZMod 2)
        (Fin.castLE hDim l)) :=
    Multiplicative.toAdd.injective (funext (hw (Pi.single i 1)))
  have hback : rowHom r (k q) = q.val := by
    change rowHom r (e.symm (MulEquiv.subgroupCongr hEq q)) = _
    exact congrArg Subtype.val (e.apply_symm_apply _)
  calc
    _ = rowHom r (k q) := hback.symm
    _ = eightFourAut (eightFourRowBasis r i) := by
      rw [rowHom_apply, hq]
      exact congrArg eightFourAut (rowValue_basis r i)

/-- Every rank-five group of order 1024 with Frattini kernel cyclic eight
times cyclic four has a marked action recorded in the table. -/
theorem rank_five_eight_four_action_chart_cover (P : FiniteGrp.{0})
    (hP : Nat.card P = 1024) (hr : Group.rank P = 5)
    (hK : Nonempty ((frattini P) ≃* EightFourKernel)) :
    ∃ (j : Fin 425)
      (S : GroupExtension EightFourKernel P RankFiveMixedBinaryQuotient) (x : Fin 5 → P),
      Function.Bijective (elementaryExtensionWord S x) ∧
        ∀ i, S.conjAct (x i) = eightFourAut (eightFourRowBasis j i) := by
  obtain ⟨u⟩ := hK
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* RankFiveMixedBinaryQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 5 → ZMod 2)
    rw [← hr]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hS : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  obtain ⟨j, w, hw⟩ := eightFour_action_coordinates hp S hS
  choose x hx using fun i : Fin 5 => S.rightHom_surjective (w (Multiplicative.ofAdd (Pi.single i 1)))
  let T := remarkExtensionQuotient S w.symm
  have hT (i : Fin 5) : T.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1) := by
    change w.symm (S.rightHom (x i)) = _
    rw [hx i, w.symm_apply_apply]
  refine ⟨j, T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hT, fun i => ?_⟩
  rw [remarkExtensionQuotient_conjAct, S.conjAct_eq_quotientActionOfCommKernel_comp,
    MonoidHom.comp_apply, hx i]
  exact hw i

end Erdos1160
