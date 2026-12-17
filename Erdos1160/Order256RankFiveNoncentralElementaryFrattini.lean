module

public import Erdos1160.ElementaryFrattiniActionObstruction
public import Erdos1160.RankFiveElementaryActionMarks
public import Erdos1160.RankFiveBinaryMark
public import Erdos1160.RankFiveElementaryCommonLineChart

import Erdos1160.ElementaryBinaryWordChart
import Erdos1160.RankSevenFrattiniAction
import all Erdos1160.ElementaryEightPairActions

/-!
# Noncentral elementary Frattini subgroups at rank five

The conjugation action is normalized on two lifts. A common fixed plane
contradicts Frattini generation, so the surviving action has a common
image line.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

/-- Rank-five groups with noncentral elementary Frattini subgroup of order eight. -/
def RankFiveNoncentralElementaryFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ Nonempty ((frattini P) ≃* Multiplicative (Fin 3 → ZMod 2)) ∧
    ¬ frattini P ≤ center P

private abbrev Q₅ := Multiplicative (Fin 5 → ZMod 2)
private abbrev N₈ := RankFiveElementaryKernelEight
private abbrev B₂ := RankFiveElementaryActivePair

private theorem q₅_square (x : Q₅) : x ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • x.toAdd i) = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

private theorem n₈_square (x : N₈) : x ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  change 2 • x.toAdd = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

private theorem conjAct_of_binary_frattini_square {P : Type} [Group P]
    (S : GroupExtension N₈ P Q₅) (x : P) : S.conjAct x ^ 2 = 1 := by
  rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, ← map_pow,
    q₅_square, map_one]

private theorem conjAct_of_binary_frattini_commute {P : Type} [Group P]
    (S : GroupExtension N₈ P Q₅) (x y : P) : Commute (S.conjAct x) (S.conjAct y) := by
  rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, MonoidHom.comp_apply]
  exact (show Commute (S.rightHom x) (S.rightHom y) from mul_comm _ _).map
    S.quotientActionOfCommKernel

private theorem conjAct_change_kernel_mark {P : Type} [Group P]
    (S : GroupExtension N₈ P Q₅) (u : MulAut N₈) (x : P) :
    (changeKernel u.symm S).conjAct x = MulAut.conj u (S.conjAct x) := by
  let T := changeKernel u.symm S
  apply MulEquiv.ext
  intro a
  apply T.inl_injective
  rw [T.inl_conjAct_comm]
  change x * S.inl (u.symm a) * x⁻¹ = S.inl (u.symm ((MulAut.conj u) (S.conjAct x) a))
  simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply, u.symm_apply_apply]
  exact (S.inl_conjAct_comm (e := x) (n := u.symm a)).symm

private theorem rank_five_noncentral_elementary_chart_cover
    (P : FiniteGrp.{0}) (hP : Nat.card P = 256)
    (hR : RankFiveNoncentralElementaryFrattini P) :
    ∃ (S : GroupExtension N₈ P Q₅) (x : Fin 5 → P),
      Function.Bijective (elementaryExtensionWord S x) ∧
      S.conjAct (x 0) = rankFiveElementaryLineFirst ∧
      S.conjAct (x 1) = rankFiveElementaryLineSecond ∧
      ∀ i : Fin 5, i ≠ 0 → i ≠ 1 → S.conjAct (x i) = 1 := by
  classical
  obtain ⟨hr, ⟨u⟩, hnc⟩ := hR
  have hp := IsPGroup.of_card (p := 2) (n := 8) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* Q₅ := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 5 → ZMod 2)
    rw [← hr]
    exact v
  let u' := u.trans tupleCoordinates.toMultiplicative
  let S := changeKernel u'.symm (extensionOfQuotient (frattini P) e)
  have hker : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  have hΦ : S.inl.range = frattini P := S.range_inl_eq_ker_rightHom.trans hker
  have hex : ∃ p : P, S.conjAct p ≠ 1 := by
    by_contra! h
    apply hnc
    rw [← hΦ]
    rintro _ ⟨z, rfl⟩
    apply mem_center_iff.mpr
    intro x
    have hz := S.inl_conjAct_comm (e := x) (n := z)
    rw [h x, MulAut.one_apply] at hz
    exact (eq_mul_inv_iff_mul_eq.mp hz).symm
  obtain ⟨p, h₁⟩ := hex
  have hex₂ : ∃ q : P, S.conjAct q ≠ 1 ∧ S.conjAct q ≠ S.conjAct p := by
    by_contra! h
    have hcard : Nat.card S.conjAct.range = 2 := (Nat.card_eq_two_iff' (1 : S.conjAct.range)).mpr
      ⟨S.conjAct.rangeRestrict p, fun he => h₁ (congrArg Subtype.val he), by
        intro a ha
        obtain ⟨q, hq⟩ := MonoidHom.mem_range.mp a.property
        apply Subtype.ext
        have hq' : S.conjAct q ≠ 1 := fun he => ha (Subtype.ext (hq.symm.trans he))
        exact hq.symm.trans (h q hq')⟩
    have hc : (centralizer (frattini P : Set P)).index = 2 := by
      rw [← hΦ, ← card_extension_commKernel_action_range S]
      rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.range_comp,
        MonoidHom.range_eq_top.mpr S.rightHom_surjective, Subgroup.map_top] at hcard
      exact hcard
    exact frattini_centralizer_index_ne_two_of_elementary hp (fun z =>
      u'.injective (by rw [map_pow, n₈_square, map_one])) hc
  obtain ⟨q, h₂, h₂₁⟩ := hex₂
  obtain ⟨w, hwp, hwq⟩ := exists_rankFive_elementary_pair_marks (S.conjAct p) (S.conjAct q)
    (conjAct_of_binary_frattini_square S p) (conjAct_of_binary_frattini_square S q)
    h₁ h₂ h₂₁.symm (conjAct_of_binary_frattini_commute S p q)
  let T := changeKernel w.symm S
  have hT₁ : T.conjAct p = rankFiveElementaryLineFirst :=
    (conjAct_change_kernel_mark S w p).trans hwp
  rcases hwq with hwq | hwq
  · have hT₂ : T.conjAct q = rankFiveElementaryLineSecond :=
      (conjAct_change_kernel_mark S w q).trans hwq
    let φ := T.quotientActionOfCommKernel
    have hφ (g : P) : φ (T.rightHom g) = T.conjAct g :=
      (DFunLike.congr_fun T.conjAct_eq_quotientActionOfCommKernel_comp g).symm
    have hRle : φ.range ≤ rankFiveElementaryLineAction.range := by
      rintro _ ⟨v, rfl⟩
      obtain ⟨g, rfl⟩ := T.rightHom_surjective v
      rw [hφ]
      exact rankFive_elementary_line_centralizing (T.conjAct g)
        (conjAct_of_binary_frattini_square T g)
        (hT₁ ▸ conjAct_of_binary_frattini_commute T p g)
        (hT₂ ▸ conjAct_of_binary_frattini_commute T q g)
    have hp_mem : rankFiveElementaryLineFirst ∈ φ.range :=
      ⟨T.rightHom p, (hφ p).trans hT₁⟩
    have hq_mem : rankFiveElementaryLineSecond ∈ φ.range :=
      ⟨T.rightHom q, (hφ q).trans hT₂⟩
    let A := rankFiveElementaryLineAction
    let a₁ : B₂ := Multiplicative.ofAdd (1, 0)
    let a₂ : B₂ := Multiplicative.ofAdd (0, 1)
    have ha₁ : A a₁ ∈ φ.range := rankFiveElementaryLineAction_first.symm ▸ hp_mem
    have ha₂ : A a₂ ∈ φ.range := rankFiveElementaryLineAction_second.symm ▸ hq_mem
    have hall : ∀ z : B₂, z = 1 ∨ z = a₁ ∨ z = a₂ ∨ z = a₁ * a₂ := by decide +kernel
    have hmem (z : B₂) : A z ∈ φ.range := by
      rcases hall z with rfl | rfl | rfl | rfl
      · exact map_one A ▸ φ.range.one_mem
      · exact ha₁
      · exact ha₂
      · rw [map_mul]
        exact φ.range.mul_mem ha₁ ha₂
    let j₀ := A.codRestrict φ.range hmem
    have hji : Function.Injective j₀ := fun _ _ h =>
      rankFiveElementaryLineAction_injective (congrArg Subtype.val h)
    have hjs : Function.Surjective j₀ := by
      intro g
      obtain ⟨z, hz⟩ := hRle g.property
      exact ⟨z, Subtype.ext hz⟩
    let j := MulEquiv.ofBijective j₀ ⟨hji, hjs⟩
    let f := j.symm.toMonoidHom.comp φ.rangeRestrict
    obtain ⟨v, hv⟩ := exists_rank_five_binary_two_coordinate_equiv f
      (j.symm.surjective.comp φ.rangeRestrict_surjective)
    have hnorm (z : Q₅) : φ z = A (f z) :=
      congrArg Subtype.val (j.apply_symm_apply (φ.rangeRestrict z)).symm
    choose x hx using fun i : Fin 5 => T.rightHom_surjective (v (Multiplicative.ofAdd (Pi.single i 1)))
    let U := remarkExtensionQuotient T v.symm
    have hU (i : Fin 5) : U.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1) := by
      change v.symm (T.rightHom (x i)) = _
      rw [hx i, v.symm_apply_apply]
    have hact (i : Fin 5) :
        U.conjAct (x i) = A (Multiplicative.ofAdd ((Pi.single i (1 : ZMod 2) : Fin 5 → ZMod 2) 0,
          (Pi.single i (1 : ZMod 2) : Fin 5 → ZMod 2) 1)) := by
      rw [remarkExtensionQuotient_conjAct, ← hφ, hx, hnorm, hv]
    refine ⟨U, x, elementaryExtensionWord_bijective_of_binary_lifts U x hU, ?_, ?_, ?_⟩
    · rw [hact, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 5) ≠ 0)]
      exact rankFiveElementaryLineAction_first
    · rw [hact, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 5) ≠ 1)]
      exact rankFiveElementaryLineAction_second
    · intro i hi₀ hi₁
      rw [hact, Pi.single_eq_of_ne hi₀.symm, Pi.single_eq_of_ne hi₁.symm]
      exact map_one A
  · have hT₂ : T.conjAct q = rankFiveElementaryPlaneSecond :=
      (conjAct_change_kernel_mark S w q).trans hwq
    have hfix (g : P) : T.conjAct g = 1 ∨
        ∀ z, z ∈ rankFiveElementaryFixedPlane ↔ T.conjAct g z = z :=
      rankFive_elementary_plane_centralizing (T.conjAct g)
        (conjAct_of_binary_frattini_square T g)
        (hT₁ ▸ conjAct_of_binary_frattini_commute T p g)
        (hT₂ ▸ conjAct_of_binary_frattini_commute T q g)
    have hTΦ : T.inl.range = frattini P := T.range_inl_eq_ker_rightHom.trans hker
    have htop := common_fixed_subgroup_eq_top_of_frattini_extension T rankFiveElementaryFixedPlane
      hp hTΦ n₈_square q₅_square hfix ⟨p, fun h => rankFiveElementaryLineFirst_ne_one (hT₁.symm.trans h)⟩
    exact (rankFiveElementaryFixedPlane_ne_top htop).elim

/-- The common-line charts bound this noncentral rank-five family. -/
theorem order256_rank_five_noncentral_elementary_frattini_le :
    gWith RankFiveNoncentralElementaryFrattini 256 ≤ 2 ^ 19 :=
  gWith_rank_five_elementary_common_line_chart_le RankFiveNoncentralElementaryFrattini 256
    rankFiveElementaryLineFirst rankFiveElementaryLineSecond
    rankFiveElementaryLineFirst_apply rankFiveElementaryLineSecond_apply q₅_square
    rank_five_noncentral_elementary_chart_cover

end Erdos1160

/-- info: 'Erdos1160.order256_rank_five_noncentral_elementary_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order256_rank_five_noncentral_elementary_frattini_le
