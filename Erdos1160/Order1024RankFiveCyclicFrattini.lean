module

public import Erdos1160.CoupledNormalizedActiveLiftCount
import Erdos1160.CoupledActiveExtension
public import Erdos1160.FrattiniQuotientStructure
import Erdos1160.RankSixElementaryCyclicAction
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases
import all Erdos1160.CoupledActiveExtension
import all Erdos1160.NormalizedElementaryActiveExtension

/-!
# Cyclic noncentral Frattini subgroups of order thirty-two

A square with odd kernel coordinate forces each nontrivial action to be
inversion. The coupled lift count bounds the normalized data for the four
passive lifts and the six swaps between them.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

/-- The cyclic Frattini kernel of order thirty-two. -/
abbrev CyclicFrattiniThirtyTwo := Multiplicative (ZMod 32)

local instance cyclicFrattiniThirtyTwoFintype : Fintype CyclicFrattiniThirtyTwo :=
  inferInstanceAs (Fintype (ZMod 32))
local instance cyclicFrattiniThirtyTwoDecidableEq : DecidableEq CyclicFrattiniThirtyTwo :=
  inferInstanceAs (DecidableEq (ZMod 32))

private abbrev CyclicRankFiveQuotient := Multiplicative (Fin 5 → ZMod 2)

private theorem cyclicRankFiveQuotient_square (q : CyclicRankFiveQuotient) : q ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • Multiplicative.toAdd q) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

private def cyclicThirtyTwoUnitMap (i : Fin 16) (x : CyclicFrattiniThirtyTwo) : CyclicFrattiniThirtyTwo :=
  Multiplicative.ofAdd (((2 * i.val + 1 : ℕ) : ZMod 32) * x.toAdd)

private def cyclicThirtyTwoInverse (i : Fin 16) : Fin 16 :=
  ![0, 5, 6, 11, 12, 1, 2, 7, 8, 13, 14, 3, 4, 9, 10, 15] i

private theorem cyclicThirtyTwoUnitMap_left_inverse :
    ∀ (i : Fin 16) (x : CyclicFrattiniThirtyTwo),
      cyclicThirtyTwoUnitMap (cyclicThirtyTwoInverse i) (cyclicThirtyTwoUnitMap i x) = x := by
  decide +kernel

private theorem cyclicThirtyTwoUnitMap_right_inverse :
    ∀ (i : Fin 16) (x : CyclicFrattiniThirtyTwo),
      cyclicThirtyTwoUnitMap i (cyclicThirtyTwoUnitMap (cyclicThirtyTwoInverse i) x) = x := by
  decide +kernel

private def cyclicThirtyTwoUnitAut (i : Fin 16) : MulAut CyclicFrattiniThirtyTwo where
  toFun := cyclicThirtyTwoUnitMap i
  invFun := cyclicThirtyTwoUnitMap (cyclicThirtyTwoInverse i)
  left_inv := cyclicThirtyTwoUnitMap_left_inverse i
  right_inv := cyclicThirtyTwoUnitMap_right_inverse i
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    exact mul_add ((2 * i.val + 1 : ℕ) : ZMod 32) x.toAdd y.toAdd

private theorem cyclicThirtyTwoUnitAut_zero : cyclicThirtyTwoUnitAut 0 = 1 := by
  apply MulEquiv.ext
  intro x
  exact (by decide +kernel : ∀ z : CyclicFrattiniThirtyTwo, cyclicThirtyTwoUnitMap 0 z = z) x

private theorem cyclicThirtyTwoUnitAut_surjective : Function.Surjective cyclicThirtyTwoUnitAut := by
  let : Finite (MulAut CyclicFrattiniThirtyTwo) := Finite.of_injective
    (fun α : MulAut CyclicFrattiniThirtyTwo => (α : CyclicFrattiniThirtyTwo → CyclicFrattiniThirtyTwo))
    DFunLike.coe_injective
  have hcard : Nat.card (MulAut CyclicFrattiniThirtyTwo) = 16 := by
    rw [IsCyclic.card_mulAut, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    decide +kernel
  have hi : Function.Injective cyclicThirtyTwoUnitAut := by
    intro i j h
    let g : CyclicFrattiniThirtyTwo := Multiplicative.ofAdd 1
    exact (by decide +kernel : Function.Injective (fun k : Fin 16 => cyclicThirtyTwoUnitMap k g))
      (congrArg (fun a : MulAut CyclicFrattiniThirtyTwo => a g) h)
  exact ((Nat.bijective_iff_injective_and_card _).mpr ⟨hi, (Nat.card_fin 16).trans hcard.symm⟩).2

private def cyclicThirtyTwoParity : CyclicFrattiniThirtyTwo →* Multiplicative (ZMod 2) :=
  (ZMod.castHom (by decide : 2 ∣ 32) (ZMod 2)).toAddMonoidHom.toMultiplicative

private theorem cyclicThirtyTwoParity_unit :
    ∀ (i : Fin 16) (a : CyclicFrattiniThirtyTwo),
      cyclicThirtyTwoParity (cyclicThirtyTwoUnitMap i a) = cyclicThirtyTwoParity a := by
  decide +kernel

private theorem cyclicThirtyTwo_odd_fixed :
    ∀ (i : Fin 16) (a : CyclicFrattiniThirtyTwo),
      cyclicThirtyTwoParity a ≠ 1 → cyclicThirtyTwoUnitMap i a = a → i = 0 := by
  decide +kernel

set_option maxRecDepth 4096 in
private theorem cyclicThirtyTwo_action_of_odd_square :
    ∀ (i : Fin 16) (a b : CyclicFrattiniThirtyTwo),
      cyclicThirtyTwoParity a ≠ 1 → b * cyclicThirtyTwoUnitMap i b = 1 →
      cyclicThirtyTwoUnitMap i a * a⁻¹ * b ^ 2 = 1 → i = 0 ∨ i = 15 := by
  intro i
  fin_cases i <;> decide +kernel

private theorem cyclicThirtyTwo_lift_square {P : Type*} [Group P]
    (S : GroupExtension CyclicFrattiniThirtyTwo P CyclicRankFiveQuotient) (x : P) :
    ∃ a : CyclicFrattiniThirtyTwo, x ^ 2 = S.inl a := by
  have hx : x ^ 2 ∈ S.rightHom.ker :=
    MonoidHom.mem_ker.mpr ((map_pow _ _ _).trans (cyclicRankFiveQuotient_square (S.rightHom x)))
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hx)
  exact ⟨a, ha.symm⟩

private theorem cyclicThirtyTwo_lift_swap {P : Type*} [Group P]
    (S : GroupExtension CyclicFrattiniThirtyTwo P CyclicRankFiveQuotient) (x y : P) :
    ∃ b : CyclicFrattiniThirtyTwo, y * x = S.inl b * (x * y) := by
  have hb : y * x * (x * y)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (y * x * (x * y)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom y) (S.rightHom x), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hb)
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

private theorem cyclicThirtyTwo_has_odd_square {P : Type*} [Group P] [Finite P] (hp : IsPGroup 2 P)
    (S : GroupExtension CyclicFrattiniThirtyTwo P CyclicRankFiveQuotient)
    (hS : S.rightHom.ker = frattini P) :
    ∃ (y : P) (a : CyclicFrattiniThirtyTwo), y ^ 2 = S.inl a ∧ cyclicThirtyTwoParity a ≠ 1 := by
  by_contra! h
  let K := cyclicThirtyTwoParity.ker.map S.inl
  let : K.Normal := ⟨fun _ hz y => by
    obtain ⟨b, hb, rfl⟩ := hz
    obtain ⟨i, hi⟩ := cyclicThirtyTwoUnitAut_surjective (S.conjAct y)
    rw [← S.inl_conjAct_comm]
    apply Subgroup.mem_map_of_mem
    change cyclicThirtyTwoParity b = 1 at hb
    change cyclicThirtyTwoParity (S.conjAct y b) = 1
    rw [← hi]
    exact (cyclicThirtyTwoParity_unit i b).trans hb⟩
  let q := QuotientGroup.mk' K
  have hq (z : P ⧸ K) : z ^ 2 = 1 := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K z
    obtain ⟨a, ha⟩ := cyclicThirtyTwo_lift_square S y
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff (y ^ 2)).mpr
    rw [ha]
    exact Subgroup.mem_map_of_mem S.inl (MonoidHom.mem_ker.mpr (h y a ha))
  have hinv (z : P ⧸ K) : z⁻¹ = z :=
    inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hq z)
  have hcomm (y z : P) : q y * q z = q z * q y := by
    calc
      q y * q z = (q y * q z)⁻¹ := (hinv _).symm
      _ = (q z)⁻¹ * (q y)⁻¹ := mul_inv_rev _ _
      _ = q z * q y := by rw [hinv, hinv]
  have hΦ := exponentTwoLayer_top_le_ker q hcomm (fun y => hq (q y))
  rw [exponentTwoLayer_top_eq_frattini hp, show q.ker = K from QuotientGroup.ker_mk' K] at hΦ
  let a : CyclicFrattiniThirtyTwo := Multiplicative.ofAdd 1
  have ha : S.inl a ∈ frattini P := hS ▸ S.range_inl_eq_ker_rightHom ▸ ⟨a, rfl⟩
  obtain ⟨b, hb, hba⟩ := hΦ ha
  exact (by decide +kernel : cyclicThirtyTwoParity a ≠ 1)
    ((S.inl_injective hba) ▸ MonoidHom.mem_ker.mp hb)

private theorem cyclicThirtyTwo_frattini_action {P : Type*} [Group P] [Finite P] (hp : IsPGroup 2 P)
    (S : GroupExtension CyclicFrattiniThirtyTwo P CyclicRankFiveQuotient)
    (hS : S.rightHom.ker = frattini P) (x : P) :
    S.conjAct x = 1 ∨ S.conjAct x = cyclicThirtyTwoUnitAut 15 := by
  obtain ⟨y, a, ha, ha'⟩ := cyclicThirtyTwo_has_odd_square hp S hS
  obtain ⟨j, hj⟩ := cyclicThirtyTwoUnitAut_surjective (S.conjAct y)
  have hy : S.conjAct y = 1 := by
    have hfix := fixed_square_of_active_lift S y a ha
    rw [← hj] at hfix
    have hj₀ := cyclicThirtyTwo_odd_fixed j a ha' hfix
    exact hj.symm.trans (hj₀.symm ▸ cyclicThirtyTwoUnitAut_zero)
  obtain ⟨i, hi⟩ := cyclicThirtyTwoUnitAut_surjective (S.conjAct x)
  obtain ⟨c, hc⟩ := cyclicThirtyTwo_lift_square S x
  obtain ⟨b, hb⟩ := cyclicThirtyTwo_lift_swap S x y
  have hn := activeSwap_mem_norm_ker S x y _ hi.symm hy c b hc hb
  have hpair := activePairRelation_of_lifts S x y _ hi.symm hy a b ha hb
  rcases cyclicThirtyTwo_action_of_odd_square i a b ha' hn hpair with rfl | rfl
  · exact Or.inl (hi.symm.trans cyclicThirtyTwoUnitAut_zero)
  · exact Or.inr hi.symm

/-- The rank-five group has a cyclic noncentral Frattini subgroup of order thirty-two. -/
def RankFiveCyclicThirtyTwoNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ Nonempty ((frattini P) ≃* CyclicFrattiniThirtyTwo) ∧ ¬ frattini P ≤ center P

private theorem rank_five_cyclic_chart_cover (P : FiniteGrp.{0}) (hP : Nat.card P = 1024)
    (hr : RankFiveCyclicThirtyTwoNoncentralFrattini P) :
    ∃ (S : GroupExtension CyclicFrattiniThirtyTwo P CyclicRankFiveQuotient) (x : Fin 5 → P),
      Function.Bijective (elementaryExtensionWord S x) ∧
      S.conjAct (x 0) = cyclicThirtyTwoUnitAut 15 ∧ ∀ i ≠ 0, S.conjAct (x i) = 1 := by
  classical
  obtain ⟨d, ⟨u⟩, hn⟩ := hr
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* CyclicRankFiveQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 5 → ZMod 2)
    rw [← d]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hS : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  let φ := S.quotientActionOfCommKernel
  have hcard : Nat.card φ.range ≤ 2 := by
    let A : Set (MulAut CyclicFrattiniThirtyTwo) := {1, cyclicThirtyTwoUnitAut 15}
    have hsub : (φ.range : Set (MulAut CyclicFrattiniThirtyTwo)) ⊆ A := by
      rintro _ ⟨q, rfl⟩
      obtain ⟨x, hx⟩ := S.rightHom_surjective q
      have hact := cyclicThirtyTwo_frattini_action hp S hS x
      rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx] at hact
      exact Set.mem_insert_iff.mpr (hact.imp id Set.mem_singleton_iff.mpr)
    have hA : A.ncard ≤ 2 := by
      simpa only [A, Set.ncard_singleton] using
        Set.ncard_insert_le (1 : MulAut CyclicFrattiniThirtyTwo) {cyclicThirtyTwoUnitAut 15}
    exact (Nat.card_coe_set_eq _).trans_le ((Set.ncard_le_ncard hsub (by simp [A])).trans hA)
  let C := centralizer (frattini P : Set P)
  have hproper : C ≠ ⊤ := by
    intro he
    apply hn
    intro x hx
    apply mem_center_iff.mpr
    intro y
    have hy : y ∈ C := he ▸ Subgroup.mem_top _
    exact (mem_centralizer_iff.mp hy x hx).symm
  have hidx : Nat.card φ.range = C.index := by
    change Nat.card S.quotientActionOfCommKernel.range = _
    rw [card_extension_commKernel_action_range, S.range_inl_eq_ker_rightHom, hS]
  have hφ : Nat.card φ.range = 2 := by
    have h := Subgroup.one_lt_index_of_ne_top hproper
    omega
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
  have hzero : T.conjAct (x 0) = cyclicThirtyTwoUnitAut 15 := by
    have hA := cyclicThirtyTwo_frattini_action hp S hS (x 0)
    rw [← remarkExtensionQuotient_conjAct S w.symm] at hA
    exact hA.resolve_left (fun h => hα (hfirst.symm.trans ((hact 0).symm.trans h)))
  exact ⟨T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hT, hzero,
    fun i hi => (hact i).trans (hrest i hi)⟩

private theorem cyclicThirtyTwo_inversion_sq : cyclicThirtyTwoUnitAut 15 ^ 2 = 1 := by
  apply MulEquiv.ext
  intro a
  have h : ∀ b : CyclicFrattiniThirtyTwo,
      cyclicThirtyTwoUnitMap 15 (cyclicThirtyTwoUnitMap 15 b) = b := by
    decide +kernel
  exact h a

private theorem cyclicThirtyTwo_inversion_ne_one : cyclicThirtyTwoUnitAut 15 ≠ 1 := by
  intro h
  let a : CyclicFrattiniThirtyTwo := Multiplicative.ofAdd 1
  have he : cyclicThirtyTwoUnitMap 15 a = a :=
    congrArg (fun α : MulAut CyclicFrattiniThirtyTwo => α a) h
  exact (by decide +kernel : cyclicThirtyTwoUnitMap 15 a ≠ a) he

private theorem cyclicThirtyTwo_inversion_fixed_le :
    Nat.card {z : CyclicFrattiniThirtyTwo // cyclicThirtyTwoUnitAut 15 z = z} ≤ 2 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

private theorem cyclicThirtyTwo_inversion_norm_ker_le :
    Nat.card {z : CyclicFrattiniThirtyTwo // z * cyclicThirtyTwoUnitAut 15 z = 1} ≤ 2 * 16 := by
  have hk := Nat.card_le_card_of_injective
    (fun z : {z : CyclicFrattiniThirtyTwo // z * cyclicThirtyTwoUnitAut 15 z = 1} => z.val)
    Subtype.val_injective
  have hN : Nat.card CyclicFrattiniThirtyTwo = 32 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [hN] at hk
  exact hk

private theorem rank_five_cyclic_passive_swaps_card :
    Nat.card (SingleActivePassiveSwapPosition 4) = 6 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

/-- The cyclic noncentral Frattini family at rank five and order 1024
has at most twenty-seven bits of coupled extension data. -/
theorem order1024_rank_five_cyclic_noncentral_frattini_le :
    gWith RankFiveCyclicThirtyTwoNoncentralFrattini 1024 ≤ 2 ^ 27 := by
  have h := gWith_coupled_active_lifts_le_of_norm_bound
    RankFiveCyclicThirtyTwoNoncentralFrattini 1024 4 2 16 (cyclicThirtyTwoUnitAut 15)
    cyclicThirtyTwo_inversion_ne_one cyclicThirtyTwo_inversion_sq cyclicThirtyTwo_inversion_fixed_le
    cyclicThirtyTwo_inversion_norm_ker_le cyclicRankFiveQuotient_square rank_five_cyclic_chart_cover
  rw [rank_five_cyclic_passive_swaps_card] at h
  exact h

end Erdos1160

/-- info: 'Erdos1160.order1024_rank_five_cyclic_noncentral_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_five_cyclic_noncentral_frattini_le
