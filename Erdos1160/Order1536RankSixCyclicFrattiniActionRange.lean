module

public import Erdos1160.Order1536RankSixCyclicFrattini
import all Erdos1160.Order1536RankSixCyclicFrattini
import all Erdos1160.CoupledActiveExtension
import all Erdos1160.NormalizedElementaryActiveExtension
import Erdos1160.FrattiniQuotientStructure
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Action range of a cyclic Frattini subgroup of order eight

The automorphism given by multiplication by three cannot act on the
Frattini subgroup. It would force every square to lie in the subgroup
of even powers, which contradicts generation of the Frattini subgroup.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

private def cyclicEightParity : CyclicKernelEight →* Multiplicative (ZMod 2) :=
  (ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)).toAddMonoidHom.toMultiplicative

private theorem cyclicEightParity_mul_unit :
    ∀ (i : Fin 4) (a : CyclicKernelEight), cyclicEightParity (cyclicEightUnitMap i a) = cyclicEightParity a := by
  decide +kernel

private theorem cyclicEight_fixed_by_nonidentity_even :
    ∀ (i : Fin 4) (a : CyclicKernelEight), i ≠ 0 → cyclicEightUnitMap i a = a → cyclicEightParity a = 1 := by
  decide +kernel

private theorem cyclicEight_active_pair_three_even : ∀ a b : CyclicKernelEight,
    b * cyclicEightUnitMap 1 b = 1 → cyclicEightUnitMap 1 a * a⁻¹ * b ^ 2 = 1 →
    cyclicEightParity a = 1 := by
  decide +kernel

private theorem cyclicEight_extension_lift_square {P : Type*} [Group P]
    (S : GroupExtension CyclicKernelEight P RankSixBinaryQuotient) (y : P) :
    ∃ a : CyclicKernelEight, y ^ 2 = S.inl a := by
  have hy : y ^ 2 ∈ S.rightHom.ker :=
    MonoidHom.mem_ker.mpr ((map_pow _ _ _).trans (rankSixBinaryQuotient_square (S.rightHom y)))
  obtain ⟨a, ha⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hy)
  exact ⟨a, ha.symm⟩

private theorem cyclicEight_extension_passive_swap {P : Type*} [Group P]
    (S : GroupExtension CyclicKernelEight P RankSixBinaryQuotient) (x y : P) :
    ∃ b : CyclicKernelEight, y * x = S.inl b * (x * y) := by
  have hb : y * x * (x * y)⁻¹ ∈ S.rightHom.ker := by
    change S.rightHom (y * x * (x * y)⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (S.rightHom y) (S.rightHom x), mul_inv_cancel]
  obtain ⟨b, hb⟩ := MonoidHom.mem_range.mp (S.range_inl_eq_ker_rightHom ▸ hb)
  exact ⟨b, by rw [hb, inv_mul_cancel_right]⟩

private theorem cyclicEight_no_multiplier_three {P : Type*} [Group P] [Finite P]
    (hp : IsPGroup 2 P) (S : GroupExtension CyclicKernelEight P RankSixBinaryQuotient)
    (hS : S.rightHom.ker = frattini P) (x : P) :
    S.conjAct x ≠ cyclicEightUnitAut 1 := by
  intro hx
  obtain ⟨a₀, ha₀⟩ := cyclicEight_extension_lift_square S x
  let K := cyclicEightParity.ker.map S.inl
  let : K.Normal := ⟨fun _ hz y => by
    obtain ⟨b, hb, rfl⟩ := hz
    obtain ⟨i, hi⟩ := cyclicEightUnitAut_surjective (S.conjAct y)
    rw [← S.inl_conjAct_comm]
    apply mem_map_of_mem
    change cyclicEightParity b = 1 at hb
    change cyclicEightParity (S.conjAct y b) = 1
    rw [← hi]
    exact (cyclicEightParity_mul_unit i b).trans hb⟩
  have hsquare (y : P) : y ^ 2 ∈ K := by
    obtain ⟨a, ha⟩ := cyclicEight_extension_lift_square S y
    rw [ha]
    apply mem_map_of_mem
    rw [MonoidHom.mem_ker]
    by_cases ht : S.conjAct y = 1
    · obtain ⟨b, hb⟩ := cyclicEight_extension_passive_swap S x y
      have hn := activeSwap_mem_norm_ker S x y _ hx ht a₀ b ha₀ hb
      have hpair := activePairRelation_of_lifts S x y _ hx ht a b ha hb
      exact cyclicEight_active_pair_three_even a b hn hpair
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

/-- The cyclic Frattini subgroup of order eight in a rank-six group either centralizes the
whole group or has centralizer of index two. -/
theorem rank_six_cyclic_frattini_noncentral_index_two (P : FiniteGrp.{0})
    (hP : Nat.card P = 512) (hr : Group.rank P = 6)
    (hC : Nonempty ((frattini P) ≃* CyclicKernelEight)) (hn : ¬ frattini P ≤ center P) :
    RankSixCyclicFrattiniIndexTwo P := by
  obtain ⟨u⟩ := hC
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 9) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* RankSixBinaryQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 6 → ZMod 2)
    rw [← hr]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hS : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  let φ := S.quotientActionOfCommKernel
  have hproper : φ.range ≠ ⊤ := by
    intro he
    have ha : cyclicEightUnitAut 1 ∈ φ.range := he ▸ Subgroup.mem_top _
    obtain ⟨q, hq⟩ := MonoidHom.mem_range.mp ha
    obtain ⟨x, hx⟩ := S.rightHom_surjective q
    apply cyclicEight_no_multiplier_three hp S hS x
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.comp_apply, hx]
    exact hq
  have hle : Nat.card φ.range ≤ 2 := by
    have h := Nat.mul_le_mul_left (Nat.card φ.range) (Subgroup.one_lt_index_of_ne_top hproper)
    rw [φ.range.card_mul_index, card_mulAut_cyclic_eight] at h
    omega
  have hidx : Nat.card φ.range = (centralizer (frattini P : Set P)).index := by
    change Nat.card S.quotientActionOfCommKernel.range = _
    rw [card_extension_commKernel_action_range, S.range_inl_eq_ker_rightHom, hS]
  have hcent : centralizer (frattini P : Set P) ≠ ⊤ := by
    intro he
    apply hn
    intro x hx
    apply mem_center_iff.mpr
    intro y
    have hy : y ∈ centralizer (frattini P : Set P) := he ▸ Subgroup.mem_top _
    exact (mem_centralizer_iff.mp hy x hx).symm
  have htwo := Subgroup.one_lt_index_of_ne_top hcent
  exact ⟨hr, ⟨u⟩, by omega⟩

/-- The rank-six cyclic noncentral Frattini family at order 1536 is covered by the
index-two chart count. -/
theorem normal_sylow_two_order1536_rank_six_cyclic_noncentral_frattini_le :
    gWith (HasNormalSylowTwoKernel (fun P => Group.rank P = 6 ∧
      Nonempty ((frattini P) ≃* CyclicKernelEight) ∧ ¬ frattini P ≤ center P)) 1536 ≤
        21495808000 := by
  apply le_trans _ normal_sylow_two_order1536_rank_six_cyclic_frattini_index_two_le
  apply Higman.gWith_le_of_order_cover
  rintro G hG ⟨P, hPn, hr, hC, hn⟩
  have hP : Nat.card P = 512 := (sylow_two_order_and_index_of_card_three_mul P (a := 9) hG).1
  exact ⟨P, hPn, rank_six_cyclic_frattini_noncentral_index_two _ hP hr hC hn⟩

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_order1536_rank_six_cyclic_noncentral_frattini_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_order1536_rank_six_cyclic_noncentral_frattini_le
