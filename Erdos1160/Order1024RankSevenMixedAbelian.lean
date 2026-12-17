module

public import Erdos1160.Order1024MixedInversionChart
public import Erdos1160.MixedAbelianEightAutomorphisms
import Erdos1160.BinaryActionFour
import Erdos1160.CoupledNormalizedActiveLiftCount
import Erdos1160.ElementaryExtensionChartCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.Order1536RankSixMixedAbelianActionRange
import all Erdos1160.Order1536RankSixMixedAbelianDoubleAction
import all Erdos1160.CoupledActiveExtension
import all Erdos1160.NormalizedElementaryActiveExtension

/-!
# Rank seven with a noncentral mixed Frattini subgroup of order eight

The conjugation image has order two or four. Each possible marked action
restricts the lift squares and swaps. The inversion count also uses the
normalized pattern of passive square parities.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset Subgroup

namespace Erdos1160

local instance : Fintype MixedAbelianKernelEight := inferInstanceAs (Fintype (ZMod 4 × ZMod 2))
local instance : DecidableEq MixedAbelianKernelEight := inferInstanceAs (DecidableEq (ZMod 4 × ZMod 2))

private theorem rankSevenMixedLiftSquare {P : Type*} [Group P]
    (S : GroupExtension MixedAbelianKernelEight P RankSevenBinaryQuotient) (y : P) :
    ∃ a : MixedAbelianKernelEight, y ^ 2 = S.inl a := by
  have hy : y ^ 2 ∈ S.rightHom.ker :=
    MonoidHom.mem_ker.mpr ((map_pow _ _ _).trans (rankSevenBinaryQuotient_square (S.rightHom y)))
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hy)
  exact ⟨a, ha.symm⟩

private theorem rankSevenMixedLiftSwap {P : Type*} [Group P]
    (S : GroupExtension MixedAbelianKernelEight P RankSevenBinaryQuotient) (x y : P) :
    ∃ b : MixedAbelianKernelEight, y * x = S.inl b * (x * y) := by
  have hb : y * x * (x * y)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (y * x * (x * y)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom y) (S.rightHom x), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hb)
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

private theorem rankSevenMixedNoOddToSecond {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (S : GroupExtension MixedAbelianKernelEight P RankSevenBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) (x : P) (j : Fin 8) (hj : j = 1 ∨ j = 5) :
    S.conjAct x ≠ mixedAbelianEightAut j := by
  intro hx
  let K := mixedAbelianEightParity.ker.map S.inl
  let : K.Normal := ⟨fun _ hz y => by
    obtain ⟨b, hb, rfl⟩ := hz
    obtain ⟨i, hi⟩ := mixedAbelianEightAut_surjective (S.conjAct y)
    rw [← S.inl_conjAct_comm]
    apply Subgroup.mem_map_of_mem
    change mixedAbelianEightParity b = 1 at hb
    change mixedAbelianEightParity (S.conjAct y b) = 1
    rw [← hi]
    exact (mixedAbelianEightParity_mul_unit i b).trans hb⟩
  have hsquare (y : P) : y ^ 2 ∈ K := by
    obtain ⟨a, ha⟩ := rankSevenMixedLiftSquare S y
    rw [ha]
    apply Subgroup.mem_map_of_mem
    rw [MonoidHom.mem_ker]
    by_cases ht : S.conjAct y = 1
    · obtain ⟨b, hb⟩ := rankSevenMixedLiftSwap S x y
      have hpair := activePairRelation_of_lifts S x y _ hx ht a b ha hb
      exact mixedAbelianEight_active_pair_even j a b hj hpair
    · obtain ⟨i, hi⟩ := mixedAbelianEightAut_surjective (S.conjAct y)
      have hi₀ : i ≠ 0 := fun h => ht (hi.symm.trans (h.symm ▸ mixedAbelianEightAut_zero))
      have h2 : (S.conjAct y) ^ 2 = 1 := by
        rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply,
          ← map_pow, rankSevenBinaryQuotient_square, map_one]
      have h2' (z : MixedAbelianKernelEight) : mixedAbelianMap i (mixedAbelianMap i z) = z :=
        congrArg (fun e : MulAut MixedAbelianKernelEight => e z) (hi ▸ h2)
      have hcomm : Commute (S.conjAct y) (S.conjAct x) := by
        simp only [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply]
        exact (Commute.all _ _).map S.quotientActionOfCommKernel
      rw [← hi, hx] at hcomm
      have hc' (z : MixedAbelianKernelEight) :
          mixedAbelianMap i (mixedAbelianMap j z) = mixedAbelianMap j (mixedAbelianMap i z) :=
        congrArg (fun e : MulAut MixedAbelianKernelEight => e z) hcomm.eq
      have hfix := fixed_square_of_active_lift S y a ha
      rw [← hi] at hfix
      exact mixedAbelianEight_fixed_by_commuting_involution_even j i a hj hi₀ h2' hc' hfix
  let q := QuotientGroup.mk' K
  have hq (z : P ⧸ K) : z ^ 2 = 1 := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K z
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (y ^ 2)).mpr (hsquare y)
  have hinv (z : P ⧸ K) : z⁻¹ = z :=
    inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hq z)
  have hcomm (y z : P) : q y * q z = q z * q y := by
    calc
      q y * q z = (q y * q z)⁻¹ := (hinv _).symm
      _ = (q z)⁻¹ * (q y)⁻¹ := mul_inv_rev _ _
      _ = q z * q y := by rw [hinv, hinv]
  have hFrattini := exponentTwoLayer_top_le_ker q hcomm (fun y => hq (q y))
  rw [exponentTwoLayer_top_eq_frattini hp, show q.ker = K from QuotientGroup.ker_mk' K] at hFrattini
  let a : MixedAbelianKernelEight := Multiplicative.ofAdd (1, 0)
  have haΦ : S.inl a ∈ frattini P :=
    hS ▸ S.range_inl_eq_ker_rightHom ▸ ⟨a, rfl⟩
  obtain ⟨b, hb, hba⟩ := hFrattini haΦ
  have he : b = a := S.inl_injective hba
  exact (by decide +kernel : mixedAbelianEightParity a ≠ 1) (he ▸ MonoidHom.mem_ker.mp hb)

private theorem rankSevenMixedActionIndices {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (S : GroupExtension MixedAbelianKernelEight P RankSevenBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) (x : P) :
    ∃ i : Fin 8, (i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6) ∧ S.conjAct x = mixedAbelianEightAut i := by
  have h2 : (S.conjAct x) ^ 2 = 1 := by
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply,
      ← map_pow, rankSevenBinaryQuotient_square, map_one]
  obtain ⟨i, hi⟩ := mixedAbelianEightAut_surjective (S.conjAct x)
  have h2' (z : MixedAbelianKernelEight) : mixedAbelianMap i (mixedAbelianMap i z) = z :=
    congrArg (fun e : MulAut MixedAbelianKernelEight => e z) (hi ▸ h2)
  have hex : ¬ (i = 1 ∨ i = 5) := fun hj =>
    rankSevenMixedNoOddToSecond hp S hS x i hj hi.symm
  have htable : ∀ i : Fin 8, ¬ (i = 1 ∨ i = 5) →
      (∀ z, mixedAbelianMap i (mixedAbelianMap i z) = z) →
      i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6 := by
    decide +kernel
  exact ⟨i, htable i hex h2', hi.symm⟩

private theorem rankSevenMixedActionRangeLe {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (S : GroupExtension MixedAbelianKernelEight P RankSevenBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) :
    S.quotientActionOfCommKernel.range ≤ mixedAbelianImage.range := by
  rintro _ ⟨q, rfl⟩
  obtain ⟨x, hx⟩ := S.rightHom_surjective q
  obtain ⟨i, hi, ha⟩ := rankSevenMixedActionIndices hp S hS x
  rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx] at ha
  rw [ha]
  rcases hi with rfl | rfl | rfl | rfl
  · exact ⟨Multiplicative.ofAdd (0, 0), rfl⟩
  · exact ⟨Multiplicative.ofAdd (0, 1), rfl⟩
  · exact ⟨Multiplicative.ofAdd (1, 0), rfl⟩
  · exact ⟨Multiplicative.ofAdd (1, 1), rfl⟩

private def mixedShearCoordinates : BinaryPair ≃* BinaryPair where
  toFun z := Multiplicative.ofAdd (z.toAdd.2, z.toAdd.1 + z.toAdd.2)
  invFun z := Multiplicative.ofAdd (z.toAdd.2 - z.toAdd.1, z.toAdd.1)
  left_inv z := by
    apply Multiplicative.toAdd.injective
    change (z.toAdd.1 + z.toAdd.2 - z.toAdd.2, z.toAdd.2) = z.toAdd
    rw [add_sub_cancel_right]
  right_inv z := by
    apply Multiplicative.toAdd.injective
    change (z.toAdd.1, z.toAdd.2 - z.toAdd.1 + z.toAdd.1) = z.toAdd
    rw [sub_add_cancel]
  map_mul' z w := by
    apply Multiplicative.toAdd.injective
    change (z.toAdd.2 + w.toAdd.2, (z.toAdd.1 + w.toAdd.1) + (z.toAdd.2 + w.toAdd.2)) =
      (z.toAdd.2 + w.toAdd.2, (z.toAdd.1 + z.toAdd.2) + (w.toAdd.1 + w.toAdd.2))
    rw [add_add_add_comm]

private theorem rankSevenMixedActionCoordinates {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (S : GroupExtension MixedAbelianKernelEight P RankSevenBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) (hφ : Nat.card S.quotientActionOfCommKernel.range = 4) :
    ∃ e : RankSevenBinaryQuotient ≃* RankSevenBinaryQuotient,
      S.quotientActionOfCommKernel (e (rankSevenVector 0)) = mixedAbelianEightAut 2 ∧
      S.quotientActionOfCommKernel (e (rankSevenVector 1)) = mixedAbelianEightAut 6 ∧
      ∀ i : Fin 7, i ≠ 0 → i ≠ 1 → S.quotientActionOfCommKernel (e (rankSevenVector i)) = 1 := by
  let : Finite (MulAut MixedAbelianKernelEight) := Finite.of_injective
    (fun a : MulAut MixedAbelianKernelEight => (a : MixedAbelianKernelEight → MixedAbelianKernelEight))
    DFunLike.coe_injective
  let φ := S.quotientActionOfCommKernel
  have heq : φ.range = mixedAbelianImage.range :=
    Subgroup.eq_of_le_of_card_ge (rankSevenMixedActionRangeLe hp S hS)
      (mixedAbelianImage_card.trans hφ.symm).le
  let e := MonoidHom.ofInjective mixedAbelianImage_injective
  let c : Multiplicative (Fin 2 → ZMod 2) ≃* BinaryPair :=
    (LinearEquiv.finTwoArrow (ZMod 2) (ZMod 2)).toAddEquiv.toMultiplicative.trans mixedShearCoordinates
  let k := (MulEquiv.subgroupCongr heq).trans (e.symm.trans c.symm)
  obtain ⟨hr, w, hw⟩ := exists_binary_action_coordinates φ k
  have hback (a : φ.range) : mixedAbelianImage (c (k a)) = a.val := by
    change mixedAbelianImage (c (c.symm (e.symm (MulEquiv.subgroupCongr heq a)))) = _
    rw [c.apply_symm_apply]
    exact congrArg Subtype.val (e.apply_symm_apply _)
  have hread (i : Fin 7) : φ (w (rankSevenVector i)) =
      mixedAbelianImage (c (Multiplicative.ofAdd
        (fun j : Fin 2 => (Pi.single i (1 : ZMod 2) : Fin 7 → ZMod 2) (Fin.castLE hr j)))) := by
    have hcoordinates : k (φ.rangeRestrict (w (rankSevenVector i))) =
        Multiplicative.ofAdd
          (fun j : Fin 2 => (Pi.single i (1 : ZMod 2) : Fin 7 → ZMod 2) (Fin.castLE hr j)) :=
      Multiplicative.toAdd.injective (funext (hw (Pi.single i 1)))
    exact (hback (φ.rangeRestrict (w (rankSevenVector i)))).symm.trans
      (congrArg (fun q => mixedAbelianImage (c q)) hcoordinates)
  refine ⟨w, ?_, ?_, fun i hi0 hi1 => ?_⟩
  · rw [hread]
    rfl
  · rw [hread]
    rfl
  · have hzero :
        (fun j : Fin 2 => (Pi.single i (1 : ZMod 2) : Fin 7 → ZMod 2) (Fin.castLE hr j)) = 0 := by
      funext j
      apply Pi.single_eq_of_ne
      intro hj
      have h := congrArg Fin.val hj
      change j.val = i.val at h
      omega
    rw [hread, hzero]
    change mixedAbelianImage (c 1) = 1
    rw [map_one, map_one]

private def mixedShear (j : Fin 2) : MulAut MixedAbelianKernelEight :=
  mixedAbelianEightAut (![2, 6] j)

private def mixedShearAction (j : Fin 2) (double : Bool) (i : Fin 7) : MulAut MixedAbelianKernelEight :=
  if i = 0 then mixedShear j else if double = true ∧ i = 1 then mixedShear 1 else 1

private def RankSevenMixedShearChart (j : Fin 2) (double : Bool) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension MixedAbelianKernelEight P RankSevenBinaryQuotient) (x : Fin 7 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧
    ∀ i, S.conjAct (x i) = mixedShearAction j double i

/-- The rank-seven groups at order 1024 whose mixed abelian Frattini subgroup is noncentral. -/
def RankSevenMixedAbelianNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 7 ∧ Nonempty (frattini P ≃* MixedAbelianKernelEight) ∧
    ¬ frattini P ≤ center P

private def rankSevenMixedBranch : Fin 4 → FiniteGrp.{0} → Prop :=
  ![RankSevenMixedShearChart 0 false, RankSevenMixedShearChart 1 false,
    RankSevenMixedStandardInversionChart, RankSevenMixedShearChart 0 true]

private theorem rank_seven_mixed_branch_cover (P : FiniteGrp.{0}) (hP : Nat.card P = 1024)
    (h : RankSevenMixedAbelianNoncentralFrattini P) : ∃ i, rankSevenMixedBranch i P := by
  obtain ⟨hr, ⟨u⟩, hn⟩ := h
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* RankSevenBinaryQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 7 → ZMod 2)
    rw [← hr]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hker : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  let φ := S.quotientActionOfCommKernel
  let C := centralizer (frattini P : Set P)
  have hcard : Nat.card φ.range = C.index := by
    change Nat.card S.quotientActionOfCommKernel.range = _
    rw [card_extension_commKernel_action_range, S.range_inl_eq_ker_rightHom, hker]
  have hdiv : Nat.card φ.range ∣ 4 := by
    have hd := Subgroup.card_dvd_of_le (rankSevenMixedActionRangeLe hp S hker)
    rwa [mixedAbelianImage_card] at hd
  have hproper : C ≠ ⊤ := by
    intro he
    apply hn
    intro x hx
    apply mem_center_iff.mpr
    intro y
    have hy : y ∈ C := he ▸ Subgroup.mem_top _
    exact (mem_centralizer_iff.mp hy x hx).symm
  have hnonone := Subgroup.one_lt_index_of_ne_top hproper
  have hcases : Nat.card φ.range = 2 ∨ Nat.card φ.range = 4 := by
    rw [hcard] at hdiv ⊢
    obtain ⟨k, hk, hc⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (show C.index ∣ 2 ^ 2 from hdiv)
    interval_cases k <;> simp_all
  have hlift (w : RankSevenBinaryQuotient ≃* RankSevenBinaryQuotient) :
      ∃ x : Fin 7 → P, (∀ i, (remarkExtensionQuotient S w.symm).rightHom (x i) = rankSevenVector i) ∧
        ∀ i, (remarkExtensionQuotient S w.symm).conjAct (x i) = φ (w (rankSevenVector i)) := by
    choose x hx using fun i : Fin 7 => S.rightHom_surjective (w (rankSevenVector i))
    refine ⟨x, ?_, ?_⟩
    · intro i
      change w.symm (S.rightHom (x i)) = rankSevenVector i
      rw [hx i, w.symm_apply_apply]
    · intro i
      rw [remarkExtensionQuotient_conjAct, S.conjAct_eq_quotientActionOfCommKernel_comp,
        MonoidHom.comp_apply, hx i]
  rcases hcases with htwo | hfour
  · obtain ⟨w, α, hα, _, hfirst, hrest⟩ := exists_single_active_binary_action 6 φ htwo
    obtain ⟨x, hT, hact⟩ := hlift w
    let T := remarkExtensionQuotient S w.symm
    have h0 : T.conjAct (x 0) = α := (hact 0).trans hfirst
    have hrest' (i : Fin 7) (hi : i ≠ 0) : T.conjAct (x i) = 1 := (hact i).trans (hrest i hi)
    obtain ⟨i, hi, hai⟩ := rankSevenMixedActionIndices hp S hker (x 0)
    have ha : α = mixedAbelianEightAut i := by
      rw [← h0, remarkExtensionQuotient_conjAct]
      exact hai
    have hshear (j : Fin 2) (hα' : α = mixedShear j) : RankSevenMixedShearChart j false P := by
      refine ⟨T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hT, fun i => ?_⟩
      by_cases hi : i = 0
      · subst i
        exact h0.trans hα'
      · simpa [mixedShearAction, hi] using hrest' i hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact (hα (ha.trans mixedAbelianEightAut_zero)).elim
    · exact ⟨0, hshear 0 ha⟩
    · have hinv : mixedAbelianEightAut 4 = MulEquiv.inv MixedAbelianKernelEight := by
        apply MulEquiv.ext
        intro a
        exact (by decide +kernel : ∀ z : MixedAbelianKernelEight, mixedAbelianMap 4 z = z⁻¹) a
      exact ⟨2, T, x, hT, (h0.trans ha).trans hinv, hrest'⟩
    · exact ⟨1, hshear 1 ha⟩
  · obtain ⟨w, hfirst, hsecond, hrest⟩ := rankSevenMixedActionCoordinates hp S hker hfour
    obtain ⟨x, hT, hact⟩ := hlift w
    let T := remarkExtensionQuotient S w.symm
    refine ⟨3, T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hT, ?_⟩
    intro i
    by_cases hi : i = 0
    · subst i
      exact (hact 0).trans hfirst
    · by_cases hi' : i = 1
      · subst i
        exact (hact 1).trans hsecond
      · simpa [mixedShearAction, hi, hi'] using (hact i).trans (hrest i hi hi')

private theorem mixedShear_fixed_card (j : Fin 2) :
    Nat.card {z : MixedAbelianKernelEight // mixedShear j z = z} = 4 := by
  rw [Nat.card_eq_fintype_card]
  fin_cases j <;> decide +kernel

private theorem mixedShear_norm_card (j : Fin 2) :
    Nat.card {z : MixedAbelianKernelEight // z * mixedShear j z = 1} = 4 := by
  rw [Nat.card_eq_fintype_card]
  fin_cases j <;> decide +kernel

private theorem rank_seven_one_shear_count (j : Fin 2) :
    gWith (RankSevenMixedShearChart j false) 1024 ≤ 2 ^ 50 := by
  have hj : (mixedShear j) ^ 2 = 1 := by
    apply MulEquiv.ext
    intro x
    change mixedShear j (mixedShear j x) = x
    exact (by decide +kernel : ∀ (i : Fin 2) (z : MixedAbelianKernelEight),
      mixedShear i (mixedShear i z) = z) j x
  have hn : mixedShear j ≠ 1 := by
    intro h
    exact (by decide +kernel : ∀ i : Fin 2,
      mixedShear i (Multiplicative.ofAdd (0, 1)) ≠ Multiplicative.ofAdd (0, 1)) j
      (DFunLike.congr_fun h _)
  have h := gWith_coupled_active_lifts_le_of_norm_bound (RankSevenMixedShearChart j false) 1024 6 4 2
    (mixedShear j) hn hj (mixedShear_fixed_card j).le (mixedShear_norm_card j).le
    rankSevenBinaryQuotient_square (by
      rintro E _ ⟨S, x, hbij, hact⟩
      refine ⟨S, x, hbij, hact 0, ?_⟩
      intro i hi
      simpa [mixedShearAction, hi] using hact i)
  have hslots : Nat.card (SingleActivePassiveSwapPosition 6) = 15 := by
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  rw [hslots] at h
  exact h.trans (by decide)

private theorem rank_seven_two_shears_count :
    gWith (RankSevenMixedShearChart 0 true) 1024 ≤ 2 ^ 52 := by
  let N := MixedAbelianKernelEight
  let α := mixedShear 0
  let β := mixedShear 1
  let F (a : MulAut N) : Set N := {z | a z = z}
  let K (a : MulAut N) : Set N := {z | z * a z = 1}
  let R : Set N := {z | α z = z ∧ z ^ 2 = 1}
  let A (i : Fin 7) : Set N := if i = 0 then F α else if i = 1 then F β else Set.univ
  let B (p : ElementarySwapPosition (Fin 7)) : Set N :=
    if p.val.1 = 0 then if p.val.2 = 1 then Set.univ else K α
    else if p.val.1 = 1 then K β else R
  have h := gWith_elementary_extension_chart_le (RankSevenMixedShearChart 0 true) 1024
    (mixedShearAction 0 true) A B (by
    rintro E _ ⟨S, x, hbij, hact⟩
    have hα : S.conjAct (x 0) = α := hact 0
    have hβ : S.conjAct (x 1) = β := hact 1
    have hpass (i : Fin 7) (hi : i ≠ 0) (hi' : i ≠ 1) : S.conjAct (x i) = 1 := by
      simpa [mixedShearAction, hi, hi'] using hact i
    choose a ha using fun i => rankSevenMixedLiftSquare S (x i)
    refine ⟨S, x, hbij, hact, ?_, ?_⟩
    · intro i
      have hfix := fixed_square_of_active_lift S (x i) (a i) (ha i)
      by_cases hi : i = 0
      · subst i
        rw [hα] at hfix
        exact ⟨⟨a 0, by exact hfix⟩, ha 0⟩
      · by_cases hi' : i = 1
        · subst i
          rw [hβ] at hfix
          exact ⟨⟨a 1, by exact hfix⟩, ha 1⟩
        · exact ⟨⟨a i, by simp [A, hi, hi']⟩, ha i⟩
    · intro p
      obtain ⟨b, hb⟩ := rankSevenMixedLiftSwap S (x p.val.1) (x p.val.2)
      have hj0 : p.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
      by_cases hi : p.val.1 = 0
      · by_cases hj : p.val.2 = 1
        · exact ⟨⟨b, by simp [B, hi, hj]⟩, hb⟩
        · have hnorm := activeSwap_mem_norm_ker S (x 0) (x p.val.2) α hα
            (hpass _ hj0 hj) (a 0) b (ha 0) (by simpa only [hi] using hb)
          change b * α b = 1 at hnorm
          exact ⟨⟨b, by
            simp only [B, ite_eq_left hi, ite_eq_right hj]
            exact hnorm⟩, hb⟩
      · have hj1 : p.val.2 ≠ 1 := by
          intro hj
          have hlt := p.property
          rw [hj] at hlt
          exact hi (by omega)
        by_cases hi' : p.val.1 = 1
        · have hnorm := activeSwap_mem_norm_ker S (x 1) (x p.val.2) β hβ
            (hpass _ hj0 hj1) (a 1) b (ha 1) (by simpa only [hi'] using hb)
          change b * β b = 1 at hnorm
          exact ⟨⟨b, by
            simp only [B, ite_eq_right hi, ite_eq_left hi']
            exact hnorm⟩, hb⟩
        · have hbfix := fixed_swap_of_passive_lifts S (x 0) (x p.val.1) (x p.val.2)
            (hpass _ hi hi') (hpass _ hj0 hj1) b hb
          rw [hα] at hbfix
          have hnorm := activeSwap_mem_norm_ker S (x p.val.1) (x p.val.2) 1
            (hpass _ hi hi') (hpass _ hj0 hj1) (a p.val.1) b (ha _) hb
          change b * (1 : MulAut N) b = 1 at hnorm
          have hpow : b ^ 2 = 1 := by simpa only [pow_two, MulAut.one_apply] using hnorm
          exact ⟨⟨b, by
            simp only [B, ite_eq_right hi, ite_eq_right hi']
            exact ⟨hbfix, hpow⟩⟩, hb⟩)
  let aBudget (i : Fin 7) : ℕ := if i = 0 then 4 else if i = 1 then 4 else 8
  let bBudget (p : ElementarySwapPosition (Fin 7)) : ℕ :=
    if p.val.1 = 0 then if p.val.2 = 1 then 8 else 4 else if p.val.1 = 1 then 4 else 2
  have hR : Nat.card R = 2 := by
    change Nat.card {z : N // α z = z ∧ z ^ 2 = 1} = 2
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  have hU : Nat.card (Set.univ : Set N) = 8 := by
    rw [Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card]
    decide +kernel
  have hA (i : Fin 7) : Nat.card (A i) ≤ aBudget i := by
    by_cases hi : i = 0
    · subst i
      exact (mixedShear_fixed_card 0).le
    · by_cases hi' : i = 1
      · subst i
        exact (mixedShear_fixed_card 1).le
      · simpa only [A, aBudget, ite_eq_right hi, ite_eq_right hi'] using hU.le
  have hB (p : ElementarySwapPosition (Fin 7)) : Nat.card (B p) ≤ bBudget p := by
    by_cases hi : p.val.1 = 0
    · by_cases hj : p.val.2 = 1
      · simpa only [B, bBudget, ite_eq_left hi, ite_eq_left hj] using hU.le
      · simp only [B, bBudget, ite_eq_left hi, ite_eq_right hj]
        exact (mixedShear_norm_card 0).le
    · by_cases hi' : p.val.1 = 1
      · simp only [B, bBudget, ite_eq_right hi, ite_eq_left hi']
        exact (mixedShear_norm_card 1).le
      · simpa only [B, bBudget, ite_eq_right hi, ite_eq_right hi'] using hR.le
  exact h.trans ((Nat.mul_le_mul (prod_le_prod fun i _ => hA i)
    (prod_le_prod fun p _ => hB p)).trans (by decide +kernel))

/-- The mixed abelian noncentral Frattini family at rank seven contributes
at most `2 ^ 53` classes of order 1024. -/
theorem order1024_rank_seven_mixed_abelian_frattini_classes_le :
    gWith RankSevenMixedAbelianNoncentralFrattini 1024 ≤ 2 ^ 53 := by
  let cap : Fin 4 → ℕ := ![2 ^ 50, 2 ^ 50, 2 ^ 51, 2 ^ 52]
  have h := Higman.gWith_le_sum_of_order_cover rankSevenMixedBranch (n := 1024)
    rank_seven_mixed_branch_cover
  have hcap (i : Fin 4) : gWith (rankSevenMixedBranch i) 1024 ≤ cap i := by
    fin_cases i
    · exact rank_seven_one_shear_count 0
    · exact rank_seven_one_shear_count 1
    · exact gWith_rank_seven_mixed_standard_inversion_le _ _ (fun _ _ h => h)
    · exact rank_seven_two_shears_count
  exact (h.trans (sum_le_sum fun i _ => hcap i)).trans_eq (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.order1024_rank_seven_mixed_abelian_frattini_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_seven_mixed_abelian_frattini_classes_le
