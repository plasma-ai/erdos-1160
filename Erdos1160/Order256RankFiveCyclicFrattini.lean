module

public import Erdos1160.Order1536RankSixCyclicFrattini
import all Erdos1160.Order1536RankSixCyclicFrattini
import all Erdos1160.Order1536RankSixCyclicFrattiniActionRange
import all Erdos1160.CoupledActiveExtension
import all Erdos1160.CoupledNormalizedActiveExtension
import all Erdos1160.NormalizedElementaryActiveExtension
import all Erdos1160.RankFiveMixedAbelianCharts
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Cyclic noncentral Frattini subgroups at order 256

Multiplication by three or five would make every square even in
the cyclic Frattini subgroup. Inversion is the only remaining
nontrivial action, and its fixed subgroup has order two.
-/

@[expose] public section

open CategoryTheory GroupExtension Finset Subgroup

namespace Erdos1160

local instance cyclicFiveKernelFintype : Fintype CyclicKernelEight :=
  inferInstanceAs (Fintype (ZMod 8))
local instance cyclicFiveKernelDecidableEq : DecidableEq CyclicKernelEight :=
  inferInstanceAs (DecidableEq (ZMod 8))

private theorem cyclicEight_active_pair_even (j : Fin 4) (hj : j = 1 ∨ j = 2) :
    ∀ a b : CyclicKernelEight,
      b * cyclicEightUnitMap j b = 1 → cyclicEightUnitMap j a * a⁻¹ * b ^ 2 = 1 →
      cyclicEightParity a = 1 := by
  rcases hj with rfl | rfl
  · exact cyclicEight_active_pair_three_even
  · decide +kernel

private theorem cyclicEight_lift_square {P Q : Type*} [Group P] [Group Q]
    (S : GroupExtension CyclicKernelEight P Q) (hQ : ∀ q : Q, q ^ 2 = 1) (y : P) :
    ∃ a : CyclicKernelEight, y ^ 2 = S.inl a := by
  have hy : y ^ 2 ∈ S.rightHom.ker :=
    MonoidHom.mem_ker.mpr ((map_pow _ _ _).trans (hQ (S.rightHom y)))
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hy)
  exact ⟨a, ha.symm⟩

private theorem cyclicEight_passive_swap {P Q : Type*} [Group P] [CommGroup Q]
    (S : GroupExtension CyclicKernelEight P Q) (x y : P) :
    ∃ b : CyclicKernelEight, y * x = S.inl b * (x * y) := by
  have hb : y * x * (x * y)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (y * x * (x * y)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom y) (S.rightHom x), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hb)
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

private theorem cyclicEight_no_multiplier {P Q : Type*} [Group P] [Finite P] [CommGroup Q]
    (hp : IsPGroup 2 P) (S : GroupExtension CyclicKernelEight P Q) (hQ : ∀ q : Q, q ^ 2 = 1)
    (hS : S.rightHom.ker = frattini P) (x : P) (j : Fin 4) (hj : j = 1 ∨ j = 2) :
    S.conjAct x ≠ cyclicEightUnitAut j := by
  intro hx
  obtain ⟨a₀, ha₀⟩ := cyclicEight_lift_square S hQ x
  let K := cyclicEightParity.ker.map S.inl
  let : K.Normal := ⟨fun _ hz y => by
    obtain ⟨b, hb, rfl⟩ := hz
    obtain ⟨i, hi⟩ := cyclicEightUnitAut_surjective (S.conjAct y)
    rw [← S.inl_conjAct_comm]
    apply Subgroup.mem_map_of_mem
    change cyclicEightParity b = 1 at hb
    change cyclicEightParity (S.conjAct y b) = 1
    rw [← hi]
    exact (cyclicEightParity_mul_unit i b).trans hb⟩
  have hsquare (y : P) : y ^ 2 ∈ K := by
    obtain ⟨a, ha⟩ := cyclicEight_lift_square S hQ y
    rw [ha]
    apply Subgroup.mem_map_of_mem
    rw [MonoidHom.mem_ker]
    by_cases ht : S.conjAct y = 1
    · obtain ⟨b, hb⟩ := cyclicEight_passive_swap S x y
      have hn := activeSwap_mem_norm_ker S x y _ hx ht a₀ b ha₀ hb
      have hpair := activePairRelation_of_lifts S x y _ hx ht a b ha hb
      exact cyclicEight_active_pair_even j hj a b hn hpair
    · obtain ⟨i, hi⟩ := cyclicEightUnitAut_surjective (S.conjAct y)
      have hi₀ : i ≠ 0 := fun h => ht (hi.symm.trans (h.symm ▸ cyclicEightUnitAut_zero))
      have hfix := fixed_square_of_active_lift S y a ha
      rw [← hi] at hfix
      exact cyclicEight_fixed_by_nonidentity_even i a hi₀ hfix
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
  let a : CyclicKernelEight := Multiplicative.ofAdd 1
  have haΦ : S.inl a ∈ frattini P :=
    hS ▸ S.range_inl_eq_ker_rightHom ▸ ⟨a, rfl⟩
  obtain ⟨b, hb, hba⟩ := hFrattini haΦ
  have he : b = a := S.inl_injective hba
  exact (by decide +kernel : cyclicEightParity a ≠ 1) (he ▸ MonoidHom.mem_ker.mp hb)

private theorem cyclicEight_frattini_action_eq_one_or_last
    {P Q : Type*} [Group P] [Finite P] [CommGroup Q]
    (hp : IsPGroup 2 P) (S : GroupExtension CyclicKernelEight P Q) (hQ : ∀ q : Q, q ^ 2 = 1)
    (hS : S.rightHom.ker = frattini P) (x : P) :
    S.conjAct x = 1 ∨ S.conjAct x = cyclicEightUnitAut 3 := by
  obtain ⟨i, hi⟩ := cyclicEightUnitAut_surjective (S.conjAct x)
  fin_cases i
  · exact Or.inl (hi.symm.trans cyclicEightUnitAut_zero)
  · exact (cyclicEight_no_multiplier hp S hQ hS x 1 (Or.inl rfl) hi.symm).elim
  · exact (cyclicEight_no_multiplier hp S hQ hS x 2 (Or.inr rfl) hi.symm).elim
  · exact Or.inr hi.symm

private abbrev RankFiveCyclicQuotient := Multiplicative (Fin 5 → ZMod 2)

private def RankFiveCyclicInversionChart (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension CyclicKernelEight P RankFiveCyclicQuotient) (x : Fin 5 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧
    S.conjAct (x 0) = cyclicEightUnitAut 3 ∧ ∀ i ≠ 0, S.conjAct (x i) = 1

private theorem rank_five_cyclic_frattini_chart_cover (P : FiniteGrp.{0})
    (hP : Nat.card P = 256) (hr : Group.rank P = 5)
    (u : (frattini P) ≃* CyclicKernelEight) (hn : ¬ frattini P ≤ center P) :
    RankFiveCyclicInversionChart P := by
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 8) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* RankFiveCyclicQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 5 → ZMod 2)
    rw [← hr]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hker : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  let φ := S.quotientActionOfCommKernel
  have hφupper : Nat.card φ.range ≤ 2 := by
    have hsub : (φ.range : Set (MulAut CyclicKernelEight)) ⊆ {1, cyclicEightUnitAut 3} := by
      rintro a ⟨q, rfl⟩
      obtain ⟨y, hy⟩ := S.rightHom_surjective q
      have hc := cyclicEight_frattini_action_eq_one_or_last hp S rankFiveMixedBinaryQuotient_square hker y
      rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hy] at hc
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hc
    change Nat.card (↑(φ.range : Set (MulAut CyclicKernelEight))) ≤ 2
    rw [Nat.card_coe_set_eq]
    refine (Set.ncard_le_ncard hsub ((Set.finite_singleton _).insert _)).trans ?_
    simpa only [Set.ncard_singleton] using Set.ncard_insert_le (1 : MulAut CyclicKernelEight)
      {cyclicEightUnitAut 3}
  have hφlower : 2 ≤ Nat.card φ.range := by
    have hcent : centralizer (frattini P : Set P) ≠ ⊤ := by
      intro he
      apply hn
      intro x hx
      apply mem_center_iff.mpr
      intro y
      have hy : y ∈ centralizer (frattini P : Set P) := he ▸ Subgroup.mem_top _
      exact (mem_centralizer_iff.mp hy x hx).symm
    change 2 ≤ Nat.card S.quotientActionOfCommKernel.range
    rw [card_extension_commKernel_action_range, S.range_inl_eq_ker_rightHom, hker]
    exact Subgroup.one_lt_index_of_ne_top hcent
  have hφ : Nat.card φ.range = 2 := le_antisymm hφupper hφlower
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
  have hremark : T.conjAct (x 0) = S.conjAct (x 0) := by
    change (remarkExtensionQuotient S w.symm).conjAct _ = _
    rw [remarkExtensionQuotient_conjAct]
  have ha : S.conjAct (x 0) = α := hremark.symm.trans ((hact 0).trans hfirst)
  have hlast := (cyclicEight_frattini_action_eq_one_or_last hp S
    rankFiveMixedBinaryQuotient_square hker (x 0)).resolve_left (fun h => hα (ha.symm.trans h))
  exact ⟨T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hT,
    hremark.trans hlast, fun i hi => (hact i).trans (hrest i hi)⟩

private theorem rank_five_cyclic_frattini_chart_le : gWith RankFiveCyclicInversionChart 256 ≤ 32768 := by
  let α := cyclicEightUnitAut 3
  let hα₂ := cyclicEightUnitAut_sq 3
  let K := (activeNorm α).ker
  let δ := activeDeviation α hα₂
  let D := δ.range
  let R := activeSwapRepresentatives α hα₂
  have hf : Nat.card {z : CyclicKernelEight // α z = z} ≤ 2 :=
    cyclicEightUnitAut_fixed_le 3 (Or.inr rfl)
  have hδker : Nat.card δ.ker ≤ 2 := by
    let f (a : δ.ker) : {z : CyclicKernelEight // α z = z} := ⟨a.val, by
      have h := congrArg (fun z : K => z.val) a.property
      change a.val * (α a.val)⁻¹ = 1 at h
      exact (mul_inv_eq_one.mp h).symm⟩
    have hinj : Function.Injective f := fun a b h =>
      Subtype.ext (congrArg (fun z : {z : CyclicKernelEight // α z = z} => z.val) h)
    exact (Nat.card_le_card_of_injective f hinj).trans hf
  have hd : 4 ≤ Nat.card D := by
    by_contra! h
    have hprod : Nat.card δ.ker * Nat.card D = Nat.card CyclicKernelEight :=
      Subgroup.card_ker_mul_card_range δ
    rw [cyclicEight_card] at hprod
    have hsmall := Nat.mul_le_mul hδker (show Nat.card D ≤ 3 by omega)
    omega
  have hk : Nat.card K ≤ 8 :=
    (Nat.card_le_card_of_injective (fun z : K => z.val) Subtype.val_injective).trans_eq cyclicEight_card
  have hr : Nat.card R ≤ 2 := by
    have hquot : Nat.card (K ⧸ D) ≤ 2 := by
      have hprod : Nat.card (K ⧸ D) * Nat.card D = Nat.card K :=
        D.card_eq_card_quotient_mul_card_subgroup.symm
      have hlarge := (Nat.mul_le_mul_left (Nat.card (K ⧸ D)) hd).trans_eq hprod
      omega
    exact (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans hquot
  have hp := (card_restrictedActivePair_le α R).trans (Nat.mul_le_mul hr hf)
  apply gWith_coupled_restricted_active_five_lifts_le RankFiveCyclicInversionChart 256 2 4 α R
    hf hp rankFiveMixedBinaryQuotient_square
  rintro P _ ⟨S, x, hbij, hactive, hpassive⟩
  obtain ⟨y, hbij', hzero, hpassive', hswap, _⟩ :=
    exists_rank_five_normalized_elementary_lifts S x α hα₂ rankFiveMixedBinaryQuotient_square
      hbij hactive hpassive
  exact ⟨S, y, hbij', hzero ▸ hactive, hpassive', hswap⟩

/-- The rank-five order-256 groups with noncentral cyclic Frattini subgroup
have at most 32,768 isomorphism classes. -/
theorem order256_rank_five_cyclic_noncentral_frattini_le :
    gWith (fun P => Group.rank P = 5 ∧ Nonempty ((frattini P) ≃* CyclicKernelEight) ∧
      ¬ frattini P ≤ center P) 256 ≤ 32768 := by
  refine (Higman.gWith_le_of_order_cover (Q := RankFiveCyclicInversionChart) ?_).trans
    rank_five_cyclic_frattini_chart_le
  rintro P hP ⟨hr, ⟨u⟩, hn⟩
  exact rank_five_cyclic_frattini_chart_cover P hP hr u hn

end Erdos1160

/--
info: 'Erdos1160.order256_rank_five_cyclic_noncentral_frattini_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order256_rank_five_cyclic_noncentral_frattini_le
