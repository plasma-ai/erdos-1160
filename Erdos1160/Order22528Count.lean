module

public import Erdos1160.Order1024RankNineCentralCount
public import Erdos1160.RestrictedKernelCount
import Erdos1160.Order3584NormalSylow
import all Erdos1160.Order3584RankEightDihedral
import all Erdos1160.PrimeDihedralExtensionCount
import Erdos1160.RankKernelCount
import Erdos1160.PrimeThreeModFourDihedral
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

open CategoryTheory Finset GroupExtension

namespace Erdos1160

local instance order22528PrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Eleven first divides a binary general linear group in dimension ten. -/
private theorem eleven_sylow_card_le {N : Type*} [Group N] [Finite N] (hN : IsPGroup 2 N)
    (T : Sylow 11 (MulAut N)) (hr : Group.rank N ≤ 11) :
    Nat.card T ≤ 11 ^ (Group.rank N / 10) := by
  have h := Nat.le_of_dvd (pow_pos (by decide : 0 < 11) _)
    (card_sylow_mulAut_dvd_gl_prime_part (by decide : 11 ≠ 2) hN T)
  rw [Higman.factorization_glCard_odd_period (p := 11) (e := 10) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)] at h
  have hzero : ∀ i : Fin 2, i.val.factorial.factorization 11 = 0 := by decide +kernel
  rwa [hzero ⟨Group.rank N / 10, by omega⟩, add_zero] at h

private theorem normal_sylow_two_22528_le : gWith HasNormalSylowTwo 22528 ≤ 2 * g 2048 := by
  apply normal_sylow_two_prime_classes_le_of_representatives 11 11 2 (by decide)
  intro P hP
  let S : Sylow 11 (MulAut P) := default
  have hs := eleven_sylow_card_le (IsPGroup.of_card hP) S (rank_le_of_card_two_pow P hP)
  have hsize : Nat.card S ≤ 11 := hs.trans <| by
    have hr := rank_le_of_card_two_pow P (a := 11) hP
    exact (Nat.pow_le_pow_right (by decide : 0 < 11) (show Group.rank P / 10 ≤ 1 by omega))
  let : Finite (MulAut P) :=
    Finite.of_injective (fun f : MulAut P => (f : P → P)) DFunLike.coe_injective
  let : Finite (Subgroup S.toSubgroup) :=
    Finite.of_injective (fun H : Subgroup S.toSubgroup => (H : Set S.toSubgroup))
      SetLike.coe_injective
  let C := Multiplicative (ZMod 11)
  have hC : Nat.card C = 11 := by simp [C]
  obtain ⟨ψ, hψ⟩ := exists_prime_action_representatives_in_sylow hC S
  let A := Option {H : Subgroup S.toSubgroup // Nat.card H = 11}
  refine ⟨A, inferInstance, ψ, ?_, hψ⟩
  have hcount := (prime_subgroups_card_bound (G := S.toSubgroup) (p := 11)).trans hsize
  rw [show Nat.card A = Nat.card {H : Subgroup S.toSubgroup // Nat.card H = 11} + 1 by
    exact Finite.card_option]
  omega

private theorem prime_rotation_action_ne_one {p : ℕ} [Fact p.Prime] {N : Type} [Group N] [Finite N] {E : FiniteGrp.{0}}
    (S : GroupExtension N E (DihedralGroup p)) (d : S.DihedralPrimeLifts)
    (hp : ¬ HasNormalPrime p E) :
    S.conjAct d.rotation ≠ 1 := by
  intro he
  let R := Subgroup.zpowers d.rotation
  let H := Subgroup.normalizer (R : Set E)
  have hr : d.rotation ∈ H := Subgroup.le_normalizer (Subgroup.mem_zpowers _)
  have hs : d.reflection ∈ H := by
    apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    change R.map (MulAut.conj d.reflection).toMonoidHom = R
    rw [MonoidHom.map_zpowers]
    change Subgroup.zpowers (d.reflection * d.rotation * d.reflection⁻¹) = R
    rw [d.conjugation, Subgroup.zpowers_inv]
  have hN (n : N) : S.inl n ∈ H := by
    have hc : d.rotation * S.inl n * d.rotation⁻¹ = S.inl n := by
      rw [← S.inl_conjAct_comm, he, MulAut.one_apply]
    apply Subgroup.centralizer_le_normalizer
    rw [Subgroup.mem_centralizer_iff]
    intro x hx
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    exact Commute.zpow_left (show Commute d.rotation (S.inl n) from mul_inv_eq_iff_eq_mul.mp hc) j
  have hsection (q : DihedralGroup p) : d.toSection q ∈ H := by
    cases q with
    | r i => exact H.pow_mem hr i.val
    | sr i => exact H.mul_mem hs (H.pow_mem hr i.val)
  have htop : H = ⊤ := by
    apply top_unique
    intro x _
    obtain ⟨n, hn⟩ : x * (d.toSection (S.rightHom x))⁻¹ ∈ S.inl.range := by
      have hq : S.rightHom (d.toSection (S.rightHom x)) = S.rightHom x :=
        d.toSection.rightInverse_rightHom (S.rightHom x)
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, hq, mul_inv_cancel]
    have hx : x = S.inl n * d.toSection (S.rightHom x) := by
      rw [hn, inv_mul_cancel_right]
    exact hx ▸ H.mul_mem (hN n) (hsection (S.rightHom x))
  have hrne : d.rotation ≠ 1 := by
    intro h
    have hh := congrArg S.rightHom h
    rw [d.rightHom_rotation, map_one, DihedralGroup.one_def] at hh
    exact (one_ne_zero : (1 : ZMod p) ≠ 0) (DihedralGroup.r.inj hh)
  have hR : Nat.card R = p := (Nat.card_zpowers _).trans (orderOf_eq_prime d.rotation_power hrne)
  exact hp ⟨R, Subgroup.normalizer_eq_top_iff.mp htop, hR⟩


/-- In the mixed Sylow case an order-eleven rotation forces the binary kernel to have rank ten. -/
private theorem order22528_mixed_cover (E : FiniteGrp.{0}) (hE : Nat.card E = 22528)
    (h2 : ¬ HasNormalSylowTwo E) (h11 : ¬ HasNormalPrime 11 E) :
    ∃ N : FiniteGrp.{0}, Nat.card N = 1024 ∧ Group.rank N = 10 ∧
      Nonempty (GroupExtension N E (DihedralGroup 11)) := by
  obtain ⟨N, hN, ⟨S⟩⟩ := extensionOfKernelOrder_dihedral_of_prime_three_mod_four_of_nonnormal_two
    (p := 11) (a := 11) E hE (by decide) h2
  let R : Sylow 11 (MulAut N) := default
  obtain ⟨T, d, hd⟩ := exists_prime_dihedral_lifts_in_sylow (p := 11) (r := 10) (by decide) hN S R
  let z : R := ⟨T.conjAct d.rotation, hd⟩
  have hz : z ≠ 1 := fun he => prime_rotation_action_ne_one T d h11 (congrArg Subtype.val he)
  have hnon : Nontrivial R := ⟨⟨z, 1, hz⟩⟩
  have hl := Finite.one_lt_card_iff_nontrivial.mpr hnon
  have hr := rank_le_of_card_two_pow N (a := 10) hN
  have hcap := eleven_sylow_card_le (IsPGroup.of_card (n := 10) hN) R (by omega)
  refine ⟨N, hN, ?_, ⟨S⟩⟩
  by_contra! hn
  rw [Nat.div_eq_of_lt (show Group.rank N < 10 by omega), pow_zero] at hcap
  omega

private theorem order22528_mixed_le :
    gWith (fun E => ¬ HasNormalSylowTwo E ∧ ¬ HasNormalPrime 11 E) 22528 ≤ 20388944098661236736 := by
  let P (N E : FiniteGrp.{0}) := Nonempty (GroupExtension N E (DihedralGroup 11))
  let F (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 1024 ∧ Group.rank N = 10 ∧ P N E
  have hcover : gWith (fun E => ¬ HasNormalSylowTwo E ∧ ¬ HasNormalPrime 11 E) 22528 ≤ gWith F 22528 :=
    Higman.gWith_le_of_order_cover fun E hE h => order22528_mixed_cover E hE h.1 h.2
  have hcount : gWith F 22528 ≤ gWith (fun N => Group.rank N = 10) 1024 * 20388944098661236736 := by
    apply gWith_by_restricted_kernel_le (fun N => Group.rank N = 10) P
    · rintro _ _ _ e ⟨S⟩
      exact ⟨changeKernel e S⟩
    · intro N hN hr
      let R : Sylow 11 (MulAut N) := default
      have hR := eleven_sylow_card_le (IsPGroup.of_card (n := 10) hN) R (by omega)
      have hc := gWith_dihedralPrime_fixed_kernel_le_frattini_involutions N (p := 11)
        (a := 10) (by decide) hN R
      rw [hr] at hR
      rw [hN, hr] at hc
      exact hc.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hR)).trans_eq (by decide +kernel))
  have hk : gWith (fun N => Group.rank N = 10) 1024 ≤ 1 :=
    (rank_two_group_classes_le 10 0).trans_eq (by decide)
  exact (hcover.trans hcount).trans ((Nat.mul_le_mul_right _ hk).trans_eq (by decide))

/-- The normal Sylow and mixed cases bound all isomorphism classes at order 22528. -/
theorem order22528_count_le : g 22528 ≤ 4369971545211957420205453991936 := by
  let F : Fin 3 → FiniteGrp.{0} → Prop :=
    ![HasNormalPrime 11, HasNormalSylowTwo, fun E => ¬ HasNormalSylowTwo E ∧ ¬ HasNormalPrime 11 E]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 22528) (P := fun _ => True) (by
    intro E _ _
    by_cases h11 : HasNormalPrime 11 E
    · exact ⟨0, h11⟩
    by_cases h2 : HasNormalSylowTwo E
    · exact ⟨1, h2⟩
    · exact ⟨2, h2, h11⟩)
  have hsum : g 22528 ≤ gWith (HasNormalPrime 11) 22528 +
      (gWith HasNormalSylowTwo 22528 + gWith (fun E => ¬ HasNormalSylowTwo E ∧ ¬ HasNormalPrime 11 E) 22528) := by
    simpa only [F, g, gWith, and_true, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one] using h
  have h11 := normal_prime_classes_le 11 2048 (by decide)
  change gWith (HasNormalPrime 11) 22528 ≤ 2048 * g 2048 at h11
  have h2 := normal_sylow_two_22528_le
  have hm := order22528_mixed_le
  have hK := order2048_classes_le_of_order6144
  omega

/-- This order fits the uniform exponent-fifteen allowance. -/
theorem order22528_count_le_two_pow_138 : g 22528 ≤ 2 ^ 138 :=
  order22528_count_le.trans (by decide)

end Erdos1160

/-- info: 'Erdos1160.order22528_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order22528_count_le
