module

public import Erdos1160.RankSixElementaryCyclicAction
import Erdos1160.CoupledActiveExtension
import Erdos1160.ElementaryExtensionChartCount
import Erdos1160.FrattiniQuotientStructure
import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import all Erdos1160.CoupledActiveExtension
import all Erdos1160.NormalizedElementaryActiveExtension

/-!
# Cyclic noncentral Frattini subgroups of order sixteen

A square with odd kernel coordinate forces each nontrivial action to be
inversion. Normalizing the four swaps against the active lift bounds the
rank-five chart by twenty-seven bits.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset Subgroup

namespace Erdos1160

/-- The cyclic Frattini kernel of order sixteen. -/
abbrev CyclicFrattiniSixteen := Multiplicative (ZMod 16)

local instance cyclicFrattiniSixteenFintype : Fintype CyclicFrattiniSixteen :=
  inferInstanceAs (Fintype (ZMod 16))
local instance cyclicFrattiniSixteenDecidableEq : DecidableEq CyclicFrattiniSixteen :=
  inferInstanceAs (DecidableEq (ZMod 16))

private abbrev CyclicRankFiveQuotient := Multiplicative (Fin 5 → ZMod 2)

private theorem cyclicBinaryQuotient_square {d : ℕ} (q : Multiplicative (Fin d → ZMod 2)) : q ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • Multiplicative.toAdd q) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

private def cyclicSixteenUnitMap (i : Fin 8) (x : CyclicFrattiniSixteen) : CyclicFrattiniSixteen :=
  Multiplicative.ofAdd (((2 * i.val + 1 : ℕ) : ZMod 16) * x.toAdd)

private def cyclicSixteenInverse (i : Fin 8) : Fin 8 := ![0, 5, 6, 3, 4, 1, 2, 7] i

private theorem cyclicSixteenUnitMap_left_inverse :
    ∀ (i : Fin 8) (x : CyclicFrattiniSixteen),
      cyclicSixteenUnitMap (cyclicSixteenInverse i) (cyclicSixteenUnitMap i x) = x := by
  decide +kernel

private theorem cyclicSixteenUnitMap_right_inverse :
    ∀ (i : Fin 8) (x : CyclicFrattiniSixteen),
      cyclicSixteenUnitMap i (cyclicSixteenUnitMap (cyclicSixteenInverse i) x) = x := by
  decide +kernel

private def cyclicSixteenUnitAut (i : Fin 8) : MulAut CyclicFrattiniSixteen where
  toFun := cyclicSixteenUnitMap i
  invFun := cyclicSixteenUnitMap (cyclicSixteenInverse i)
  left_inv := cyclicSixteenUnitMap_left_inverse i
  right_inv := cyclicSixteenUnitMap_right_inverse i
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    exact mul_add ((2 * i.val + 1 : ℕ) : ZMod 16) x.toAdd y.toAdd

private theorem cyclicSixteenUnitAut_zero : cyclicSixteenUnitAut 0 = 1 := by
  apply MulEquiv.ext
  intro x
  exact (by decide +kernel : ∀ z : CyclicFrattiniSixteen, cyclicSixteenUnitMap 0 z = z) x

private theorem cyclicSixteenUnitAut_surjective : Function.Surjective cyclicSixteenUnitAut := by
  let : Finite (MulAut CyclicFrattiniSixteen) := Finite.of_injective
    (fun α : MulAut CyclicFrattiniSixteen => (α : CyclicFrattiniSixteen → CyclicFrattiniSixteen))
    DFunLike.coe_injective
  have hcard : Nat.card (MulAut CyclicFrattiniSixteen) = 8 := by
    rw [IsCyclic.card_mulAut, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    decide +kernel
  have hi : Function.Injective cyclicSixteenUnitAut := by
    intro i j h
    let g : CyclicFrattiniSixteen := Multiplicative.ofAdd 1
    exact (by decide +kernel : Function.Injective (fun k : Fin 8 => cyclicSixteenUnitMap k g))
      (congrArg (fun a : MulAut CyclicFrattiniSixteen => a g) h)
  exact ((Nat.bijective_iff_injective_and_card _).mpr ⟨hi, (Nat.card_fin 8).trans hcard.symm⟩).2

private def cyclicSixteenParity : CyclicFrattiniSixteen →* Multiplicative (ZMod 2) :=
  (ZMod.castHom (by decide : 2 ∣ 16) (ZMod 2)).toAddMonoidHom.toMultiplicative

private theorem cyclicSixteenParity_unit :
    ∀ (i : Fin 8) (a : CyclicFrattiniSixteen),
      cyclicSixteenParity (cyclicSixteenUnitMap i a) = cyclicSixteenParity a := by
  decide +kernel

private theorem cyclicSixteen_odd_fixed :
    ∀ (i : Fin 8) (a : CyclicFrattiniSixteen),
      cyclicSixteenParity a ≠ 1 → cyclicSixteenUnitMap i a = a → i = 0 := by
  decide +kernel

private theorem cyclicSixteen_action_of_odd_square :
    ∀ (i : Fin 8) (a b : CyclicFrattiniSixteen),
      cyclicSixteenParity a ≠ 1 → b * cyclicSixteenUnitMap i b = 1 →
      cyclicSixteenUnitMap i a * a⁻¹ * b ^ 2 = 1 → i = 0 ∨ i = 7 := by
  decide +kernel

private theorem cyclicSixteen_lift_square {d : ℕ} {P : Type*} [Group P]
    (S : GroupExtension CyclicFrattiniSixteen P (Multiplicative (Fin d → ZMod 2))) (x : P) :
    ∃ a : CyclicFrattiniSixteen, x ^ 2 = S.inl a := by
  have hx : x ^ 2 ∈ S.rightHom.ker :=
    MonoidHom.mem_ker.mpr ((map_pow _ _ _).trans (cyclicBinaryQuotient_square (S.rightHom x)))
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hx)
  exact ⟨a, ha.symm⟩

private theorem cyclicSixteen_lift_swap {d : ℕ} {P : Type*} [Group P]
    (S : GroupExtension CyclicFrattiniSixteen P (Multiplicative (Fin d → ZMod 2))) (x y : P) :
    ∃ b : CyclicFrattiniSixteen, y * x = S.inl b * (x * y) := by
  have hb : y * x * (x * y)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (y * x * (x * y)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom y) (S.rightHom x), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hb)
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

private theorem cyclicSixteen_has_odd_square {d : ℕ} {P : Type*} [Group P] [Finite P] (hp : IsPGroup 2 P)
    (S : GroupExtension CyclicFrattiniSixteen P (Multiplicative (Fin d → ZMod 2)))
    (hS : S.rightHom.ker = frattini P) :
    ∃ (y : P) (a : CyclicFrattiniSixteen), y ^ 2 = S.inl a ∧ cyclicSixteenParity a ≠ 1 := by
  by_contra! h
  let K := cyclicSixteenParity.ker.map S.inl
  let : K.Normal := ⟨fun _ hz y => by
    obtain ⟨b, hb, rfl⟩ := hz
    obtain ⟨i, hi⟩ := cyclicSixteenUnitAut_surjective (S.conjAct y)
    rw [← S.inl_conjAct_comm]
    apply Subgroup.mem_map_of_mem
    change cyclicSixteenParity b = 1 at hb
    change cyclicSixteenParity (S.conjAct y b) = 1
    rw [← hi]
    exact (cyclicSixteenParity_unit i b).trans hb⟩
  let q := QuotientGroup.mk' K
  have hq (z : P ⧸ K) : z ^ 2 = 1 := by
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective K z
    obtain ⟨a, ha⟩ := cyclicSixteen_lift_square S y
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
  let a : CyclicFrattiniSixteen := Multiplicative.ofAdd 1
  have ha : S.inl a ∈ frattini P := hS ▸ S.range_inl_eq_ker_rightHom ▸ ⟨a, rfl⟩
  obtain ⟨b, hb, hba⟩ := hΦ ha
  exact (by decide +kernel : cyclicSixteenParity a ≠ 1)
    ((S.inl_injective hba) ▸ MonoidHom.mem_ker.mp hb)

private theorem cyclicSixteen_frattini_action {d : ℕ} {P : Type*} [Group P] [Finite P] (hp : IsPGroup 2 P)
    (S : GroupExtension CyclicFrattiniSixteen P (Multiplicative (Fin d → ZMod 2)))
    (hS : S.rightHom.ker = frattini P) (x : P) :
    S.conjAct x = 1 ∨ S.conjAct x = cyclicSixteenUnitAut 7 := by
  obtain ⟨y, a, ha, ha'⟩ := cyclicSixteen_has_odd_square hp S hS
  obtain ⟨j, hj⟩ := cyclicSixteenUnitAut_surjective (S.conjAct y)
  have hy : S.conjAct y = 1 := by
    have hfix := fixed_square_of_active_lift S y a ha
    rw [← hj] at hfix
    have hj₀ := cyclicSixteen_odd_fixed j a ha' hfix
    exact hj.symm.trans (hj₀.symm ▸ cyclicSixteenUnitAut_zero)
  obtain ⟨i, hi⟩ := cyclicSixteenUnitAut_surjective (S.conjAct x)
  obtain ⟨c, hc⟩ := cyclicSixteen_lift_square S x
  obtain ⟨b, hb⟩ := cyclicSixteen_lift_swap S x y
  have hn := activeSwap_mem_norm_ker S x y _ hi.symm hy c b hc hb
  have hpair := activePairRelation_of_lifts S x y _ hi.symm hy a b ha hb
  rcases cyclicSixteen_action_of_odd_square i a b ha' hn hpair with rfl | rfl
  · exact Or.inl (hi.symm.trans cyclicSixteenUnitAut_zero)
  · exact Or.inr hi.symm

/-- The rank-five group has a cyclic noncentral Frattini subgroup of order sixteen. -/
def RankFiveCyclicNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 5 ∧ Nonempty ((frattini P) ≃* CyclicFrattiniSixteen) ∧ ¬ frattini P ≤ center P

private theorem cyclicSixteen_chart_cover (d : ℕ) (P : FiniteGrp.{0})
    (hp : IsPGroup 2 P) (hr : Group.rank P = d + 1)
    (hu : Nonempty ((frattini P) ≃* CyclicFrattiniSixteen)) (hn : ¬ frattini P ≤ center P) :
    ∃ (S : GroupExtension CyclicFrattiniSixteen P (Multiplicative (Fin (d + 1) → ZMod 2)))
        (x : Fin (d + 1) → P),
      Function.Bijective (elementaryExtensionWord S x) ∧
      S.conjAct (x 0) = cyclicSixteenUnitAut 7 ∧ ∀ i ≠ 0, S.conjAct (x i) = 1 := by
  classical
  obtain ⟨u⟩ := hu
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* Multiplicative (Fin (d + 1) → ZMod 2) := by
    rw [← hr]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hS : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  let φ := S.quotientActionOfCommKernel
  have hcard : Nat.card φ.range ≤ 2 := by
    let A : Set (MulAut CyclicFrattiniSixteen) := {1, cyclicSixteenUnitAut 7}
    have hsub : (φ.range : Set (MulAut CyclicFrattiniSixteen)) ⊆ A := by
      rintro _ ⟨q, rfl⟩
      obtain ⟨x, hx⟩ := S.rightHom_surjective q
      have hact := cyclicSixteen_frattini_action hp S hS x
      rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx] at hact
      exact Set.mem_insert_iff.mpr (hact.imp id Set.mem_singleton_iff.mpr)
    have hA : A.ncard ≤ 2 := by
      simpa only [A, Set.ncard_singleton] using
        Set.ncard_insert_le (1 : MulAut CyclicFrattiniSixteen) {cyclicSixteenUnitAut 7}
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
  obtain ⟨w, α, hα, _, hfirst, hrest⟩ := exists_single_active_binary_action d φ hφ
  choose x hx using fun i : Fin (d + 1) => S.rightHom_surjective (w (Multiplicative.ofAdd (Pi.single i 1)))
  let T := remarkExtensionQuotient S w.symm
  have hT (i : Fin (d + 1)) : T.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1) := by
    change w.symm (S.rightHom (x i)) = _
    rw [hx i, w.symm_apply_apply]
  have hact (i : Fin (d + 1)) :
      T.conjAct (x i) = φ (w (Multiplicative.ofAdd (Pi.single i 1))) := by
    rw [remarkExtensionQuotient_conjAct, S.conjAct_eq_quotientActionOfCommKernel_comp]
    change φ (S.rightHom (x i)) = _
    rw [hx i]
  have hzero : T.conjAct (x 0) = cyclicSixteenUnitAut 7 := by
    have hA := cyclicSixteen_frattini_action hp S hS (x 0)
    rw [← remarkExtensionQuotient_conjAct S w.symm] at hA
    exact hA.resolve_left (fun h => hα (hfirst.symm.trans ((hact 0).symm.trans h)))
  exact ⟨T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hT, hzero,
    fun i hi => (hact i).trans (hrest i hi)⟩

private def cyclicSixteenShort (a : CyclicFrattiniSixteen) : Prop := a.toAdd.val < 2

private instance (a : CyclicFrattiniSixteen) : Decidable (cyclicSixteenShort a) :=
  inferInstanceAs (Decidable (_ < 2))

private theorem cyclicSixteen_normalize_swap :
    ∀ b : CyclicFrattiniSixteen, ∃ c : CyclicFrattiniSixteen,
      cyclicSixteenShort (c * (cyclicSixteenUnitAut 7 c)⁻¹ * b) := by
  decide +kernel

private theorem rank_five_cyclic_normalized_chart_cover (P : FiniteGrp.{0})
    (hP : Nat.card P = 512) (hr : RankFiveCyclicNoncentralFrattini P) :
    ∃ (S : GroupExtension CyclicFrattiniSixteen P CyclicRankFiveQuotient) (y : Fin 5 → P),
      Function.Bijective (elementaryExtensionWord S y) ∧ S.conjAct (y 0) = cyclicSixteenUnitAut 7 ∧
      (∀ i ≠ 0, S.conjAct (y i) = 1) ∧ ∀ i ≠ 0,
        ∃ b : {a : CyclicFrattiniSixteen // cyclicSixteenShort a},
          y i * y 0 = S.inl b * (y 0 * y i) := by
  obtain ⟨rank, hu, hn⟩ := hr
  obtain ⟨S, x, hbij, ha, hp⟩ := cyclicSixteen_chart_cover 4 P
    (IsPGroup.of_card (n := 9) hP) rank hu hn
  have hsw (i : Fin 5) : ∃ c : CyclicFrattiniSixteen,
      ∃ b : {a : CyclicFrattiniSixteen // cyclicSixteenShort a},
        (S.inl c * x i) * x 0 = S.inl b * (x 0 * (S.inl c * x i)) := by
    obtain ⟨b, hb⟩ := cyclicSixteen_lift_swap S (x 0) (x i)
    obtain ⟨c, hc⟩ := cyclicSixteen_normalize_swap b
    exact ⟨c, ⟨_, hc⟩, change_activeSwap S _ _ _ ha b c hb⟩
  choose c hc using hsw
  let y (i : Fin 5) := if i = 0 then x i else S.inl (c i) * x i
  have h0 : y 0 = x 0 := by simp [y]
  refine ⟨S, y, elementaryExtensionWord_bijective_congr S x y ?_ hbij, h0 ▸ ha, ?_, ?_⟩
  · intro i
    by_cases hi : i = 0 <;> simp [y, hi, S.rightHom_inl]
  · intro i hi
    have htriv : S.conjAct (S.inl (c i)) = 1 := by
      rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply,
        S.rightHom_inl, map_one]
    simp only [y, ite_eq_right hi, map_mul, htriv, hp i hi, one_mul]
  · intro i hi
    simpa only [h0, y, ite_eq_right hi] using hc i

/-- The cyclic noncentral Frattini family at rank five and order 512
has at most twenty-seven bits of normalized extension data. -/
theorem order512_rank_five_cyclic_noncentral_frattini_le :
    gWith RankFiveCyclicNoncentralFrattini 512 ≤ 2 ^ 27 := by
  let Fixed : Set CyclicFrattiniSixteen := {z | cyclicSixteenUnitAut 7 z = z}
  let Short : Set CyclicFrattiniSixteen := {z | cyclicSixteenShort z}
  let A (i : Fin 5) : Set CyclicFrattiniSixteen := if i = 0 then Fixed else Set.univ
  let B (p : ElementarySwapPosition (Fin 5)) : Set CyclicFrattiniSixteen :=
    if p.val.1 = 0 then Short else Fixed
  let action (i : Fin 5) : MulAut CyclicFrattiniSixteen := if i = 0 then cyclicSixteenUnitAut 7 else 1
  have hchart := gWith_elementary_extension_chart_le RankFiveCyclicNoncentralFrattini 512 action A B (by
    intro P hP h
    obtain ⟨S, y, hbij, ha, hp, hsw⟩ := rank_five_cyclic_normalized_chart_cover P hP h
    refine ⟨S, y, hbij, fun i => ?_, fun i => ?_, fun p => ?_⟩
    · by_cases hi : i = 0
      · subst i
        simpa [action] using ha
      · simpa [action, hi] using hp i hi
    · obtain ⟨a, hA⟩ := cyclicSixteen_lift_square S (y i)
      by_cases hi : i = 0
      · subst i
        have hf := fixed_square_of_active_lift S (y 0) a hA
        rw [ha] at hf
        exact ⟨⟨a, by simp [A, Fixed, hf]⟩, hA⟩
      · exact ⟨⟨a, by simp [A, hi]⟩, hA⟩
    · have hj : p.val.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) p.property)
      by_cases hi : p.val.1 = 0
      · obtain ⟨b, hb⟩ := hsw p.val.2 hj
        exact ⟨⟨b, by simp [B, hi, Short]⟩, by simpa only [hi] using hb⟩
      · obtain ⟨b, hb⟩ := cyclicSixteen_lift_swap S (y p.val.1) (y p.val.2)
        have hf := fixed_swap_of_passive_lifts S (y 0) (y p.val.1) (y p.val.2)
          (hp _ hi) (hp _ hj) b hb
        rw [ha] at hf
        exact ⟨⟨b, by simp [B, hi, Fixed, hf]⟩, hb⟩)
  have hF : Nat.card Fixed = 2 := by
    change Nat.card {z : CyclicFrattiniSixteen // cyclicSixteenUnitAut 7 z = z} = 2
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  have hS : Nat.card Short = 2 := by
    change Nat.card {z : CyclicFrattiniSixteen // cyclicSixteenShort z} = 2
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  have hU : Nat.card (Set.univ : Set CyclicFrattiniSixteen) = 16 := by
    rw [Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let aBudget (i : Fin 5) : ℕ := if i = 0 then 2 else 16
  have hA (i : Fin 5) : Nat.card (A i) ≤ aBudget i := by
    by_cases hi : i = 0
    · simpa only [A, aBudget, ite_eq_left hi] using hF.le
    · simpa only [A, aBudget, ite_eq_right hi] using hU.le
  have hB (p : ElementarySwapPosition (Fin 5)) : Nat.card (B p) ≤ 2 := by
    by_cases hi : p.val.1 = 0
    · simpa only [B, ite_eq_left hi] using hS.le
    · simpa only [B, ite_eq_right hi] using hF.le
  exact hchart.trans ((Nat.mul_le_mul
    (prod_le_prod fun i _ => hA i) (prod_le_prod fun p _ => hB p)).trans (by decide +kernel))

end Erdos1160

/-- info: 'Erdos1160.order512_rank_five_cyclic_noncentral_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order512_rank_five_cyclic_noncentral_frattini_le
