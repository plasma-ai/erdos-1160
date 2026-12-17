module

public import Erdos1160.Order3072RankFiveDihedral
public import Erdos1160.BinaryTernaryFrattiniLangGenerators
import Erdos1160.BinaryInvolutionSum
import Erdos1160.BinaryTernaryMovingSix
import Erdos1160.FrattiniImageSylowThree
import Erdos1160.FrattiniMixedLangOrbitCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OrderFiveHundredTwelveRankTwo
import Erdos1160.Order512RankThreeVerifiedCount
import Erdos1160.Order512RankFourCount
import Erdos1160.Order1536NormalThreeWeighted
import Erdos1160.Order512CentralFrattiniWeighted
import Erdos1160.Order512RankSixNoncentralBudget
import Erdos1160.RestrictedKernelCount
import all Erdos1160.BinaryTernaryInverterSplit
import all Erdos1160.BinaryTernaryMovingDimensions
import all Erdos1160.OrderSixtyFourFrattiniInverters
import all Erdos1160.Order1536NoncentralFrattiniReduction
import all Erdos1160.Order3072RankFiveDihedral

/-!
# Dihedral reflection weights from Lang displacements

Each moving orbit contributes only a displacement from the Frattini
subgroup. Its cardinality is the subgroup order divided by the number
of Frattini elements fixed by the rotation.
-/

@[expose] public section

namespace Erdos1160

private theorem card_binary_inverters_le_involutionSum_mul_moving
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1) :
    Nat.card (BinaryInverters a) ≤
      binaryInvolutionSum (Module.finrank (ZMod 2) (ternaryFixed a)) *
        Nat.card (BinaryInverters (ternaryMovingRotation a ha)) := by
  let F := ternaryFixed a
  let M := ternaryMoving a
  let : Finite (F ≃ₗ[ZMod 2] F) :=
    Finite.of_injective (fun e : F ≃ₗ[ZMod 2] F => (e : F → F)) DFunLike.coe_injective
  let : Finite (M ≃ₗ[ZMod 2] M) :=
    Finite.of_injective (fun e : M ≃ₗ[ZMod 2] M => (e : M → M)) DFunLike.coe_injective
  have hmap (b : BinaryInverters a) (x : F) : b.val x ∈ F := by
    have hx := (mem_ternaryFixed_iff a x).mp x.property
    have he : b.val (x : V) = a (a (b.val (x : V))) :=
      (congrArg b.val hx.symm).trans (inverter_apply ha b.property.2 x)
    exact (mem_ternaryFixed_iff a _).mpr
      ((congrArg a he).trans (ternary_cube_apply ha (b.val x)))
  let I := {e : F ≃ₗ[ZMod 2] F // e ^ 2 = 1}
  let fixed (b : BinaryInverters a) : I := ⟨binaryRestrict F b.val (hmap b), by
    apply LinearEquiv.ext
    intro x
    apply Subtype.ext
    change b.val (b.val x) = (x : V)
    exact DFunLike.congr_fun b.property.1 (x : V)⟩
  let encode (b : BinaryInverters a) : I × BinaryInverters (ternaryMovingRotation a ha) :=
    (fixed b,
      ⟨ternaryMovingInverter a b.val ha b.property.2,
        ternaryMovingInverter_sq a b.val ha b.property.2 b.property.1,
        ternaryMovingInverter_mul_rotation a b.val ha b.property.2⟩)
  have hinj : Function.Injective encode := by
    intro b c h
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    have hx : x ∈ ternaryFixed a ⊔ ternaryMoving a := by
      rw [(ternaryFixed_isCompl_moving a ha).sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    have hy' : b.val y = c.val y := congrArg (fun p => ((p.1.val ⟨y, hy⟩ : F) : V)) h
    have hz' : b.val z = c.val z := congrArg (fun p => ((p.2.val ⟨z, hz⟩ : M) : V)) h
    rw [map_add, map_add, hy', hz']
  have hc := Nat.card_le_card_of_injective encode hinj
  rw [Nat.card_prod] at hc
  have he : Nat.card I = Nat.card {e : F ≃ₗ[ZMod 2] F // Function.Involutive e} := by
    apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
    intro e
    exact ⟨fun h x => DFunLike.congr_fun h x, fun h => LinearEquiv.ext h⟩
  have hI : Nat.card I ≤ binaryInvolutionSum (Module.finrank (ZMod 2) F) :=
    he ▸ card_binary_involutive_linear_equiv_le_involutionSum
  exact hc.trans (Nat.mul_le_mul_right _ hI)

private def movingInverterCap (k : ℕ) : ℕ :=
  if k = 1 then 3 else if k = 2 then 30 else if k = 3 then 1395 else 200787

private theorem card_moving_inverters_le
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1) (hfree : ∀ x, a x = x → x = 0)
    (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 4) (hm : Module.finrank (ZMod 2) V = 2 * k) :
    Nat.card (BinaryInverters a) ≤ movingInverterCap k := by
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  interval_cases k
  · exact card_binary_inverters_le_three ha hfree hm
  · exact card_binary_inverters_le_thirty ha hfree hm (five_le_card_invariant_binary_planes a ha hfree hm)
  · exact card_binary_inverters_le_1395 ha hfree hm
  · have h := (card_binary_inverters_le_moved_subspaces ha hfree (by decide : 0 < 4) hm).trans
      (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective)
    rw [Higman.card_dimSubspace_eq_gaussCard, ← Higman.gaussProduct_eq_gaussCard, hm] at h
    exact h.trans_eq (by decide +kernel)

private def order512JointInverterCap (r : ℕ) : ℕ :=
  ![0, 0, 384, 6144, 98304, 540672, 1941504, 2678784, 4853760, 6696960]
    ⟨r % 10, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 12000 in
private theorem joint_lang_inverter_arithmetic :
    ∀ (r d j : Fin 10) (k : Fin 5), 1 ≤ k.val → d.val + 2 * k.val = r.val →
      j.val ≤ 9 - r.val → 2 ^ j.val * 2 ^ d.val ≤ 32 →
      ((binaryInvolutionSum d.val * movingInverterCap k.val) *
        ((2 ^ j.val) ^ d.val * (2 ^ (9 - r.val) / 2 ^ j.val) ^ k.val)) *
        (2 ^ j.val * 2 ^ d.val) ≤ order512JointInverterCap r.val := by
  intro r
  fin_cases r <;> decide +kernel

private theorem moving_finrank_eq_two_mul_of_rank_le_nine
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1) (hne : a ≠ 1)
    (hV : Module.finrank (ZMod 2) V ≤ 9) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ Module.finrank (ZMod 2) (ternaryMoving a) = 2 * k := by
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let M := ternaryMoving a
  let m := Module.finrank (ZMod 2) M
  let : Module.Finite (ZMod 2) M := Module.Finite.of_finite
  have hmod := binary_card_mod_three_of_fixed_free (ternaryMovingRotation a ha)
    (ternaryMovingRotation_cube a ha) (ternaryMovingRotation_free a ha)
  change Nat.card M % 3 = 1 at hmod
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod] at hmod
  have hm0 : m ≠ 0 := by
    intro hm
    have hM : M = ⊥ := Submodule.finrank_eq_zero.mp hm
    have hF : ternaryFixed a = ⊤ := by
      simpa only [show ternaryMoving a = ⊥ from hM, sup_bot_eq] using
        (ternaryFixed_isCompl_moving a ha).sup_eq_top
    apply hne
    apply LinearEquiv.ext
    intro x
    exact (mem_ternaryFixed_iff a x).mp (hF.symm ▸ Submodule.mem_top)
  have hm9 := (Submodule.finrank_le M).trans hV
  change m ≤ 9 at hm9
  change 2 ^ m % 3 = 1 at hmod
  have harith : ∀ i : Fin 10, 2 ^ i.val % 3 = 1 → i.val ≠ 0 →
      ∃ k : Fin 5, 1 ≤ k.val ∧ i.val = 2 * k.val := by decide +kernel
  obtain ⟨k, hk, hmk⟩ := harith ⟨m, by omega⟩ hmod hm0
  exact ⟨k.val, hk, by omega, hmk⟩

private theorem card_order512_joint_inverters_le
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 512)
    (a : MulAut N) (ha : orderOf a = 3) (hF : Nat.card {x : N // a x = x} ≤ 32) :
    Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧
      b * a = a⁻¹ * b} * Nat.card {x : N // a x = x} ≤ order512JointInverterCap (Group.rank N) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Q := N ⧸ frattini N
  let V := Fin (Group.rank N) → ZMod 2
  let f := frattiniQuotientMulAut N
  let u := f a
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let : Finite (MulAut Q) :=
    Finite.of_injective (fun e : MulAut Q => (e : Q → Q)) DFunLike.coe_injective
  have hp := IsPGroup.of_card (p := 2) (n := 9) hN
  have hune : u ≠ 1 := frattini_order_three_ne_one hp a ha
  obtain ⟨e⟩ := frattini_binary_coordinates hp
  let A := MulAut.congr e u
  let α := binaryMulAutLinearEquiv V A
  have hα : α ^ 3 = 1 := by
    have hpow : a ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ha)
    change (binaryMulAutLinearEquiv V (MulAut.congr e (f a))) ^ 3 = 1
    rw [← map_pow, ← map_pow, ← map_pow, hpow, map_one, map_one, map_one]
  have hαne : α ≠ 1 := by
    intro h
    apply hune
    have hA : A = 1 := (binaryMulAutLinearEquiv V).injective
      (h.trans (map_one (binaryMulAutLinearEquiv V)).symm)
    exact (MulAut.congr e).injective (hA.trans (map_one (MulAut.congr e)).symm)
  have hdim : Module.finrank (ZMod 2) V = Group.rank N := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨hr, hΦ⟩ := card_frattini_of_two_pow_card (n := 9) hN
  let d := Module.finrank (ZMod 2) (ternaryFixed α)
  let M := ternaryMoving α
  let m := Module.finrank (ZMod 2) M
  let s := Nat.card {x : frattini N // a (x : N) = (x : N)}
  have hfc := card_binary_frattini_fixed_eq a e
  change Nat.card {x : Q // u x = x} = Nat.card (ternaryFixed α) at hfc
  have hfcpow : Nat.card {x : Q // u x = x} = 2 ^ d := by
    rw [hfc, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hprod := card_frattini_fixed_eq_mul hp a ha
  rw [hfcpow] at hprod
  change Nat.card {x : N // a x = x} = s * 2 ^ d at hprod
  have hsplit := (ternaryFixed_finrank_add_moving α hα).trans hdim
  change d + m = Group.rank N at hsplit
  obtain ⟨k, hk, hk', hm⟩ := moving_finrank_eq_two_mul_of_rank_le_nine α hα hαne (hdim.trans_le hr)
  change m = 2 * k at hm
  let F := (frattiniSubgroupAut N a).toMonoidHom.eqLocus (MonoidHom.id (frattini N))
  have hs' : Nat.card {x : frattini N // frattiniSubgroupAut N a x = x} = s := by
    apply Nat.card_congr (Equiv.subtypeEquivRight ?_)
    intro x
    exact ⟨congrArg Subtype.val, fun he => Subtype.ext he⟩
  have hsdvd : s ∣ 2 ^ (9 - Group.rank N) := by
    have h := Subgroup.card_subgroup_dvd_card F
    change Nat.card {x : frattini N // frattiniSubgroupAut N a x = x} ∣ Nat.card (frattini N) at h
    rwa [hs', hΦ] at h
  obtain ⟨j, hj, hs⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hsdvd
  let q := Nat.card (Set.range (automorphismDisplacement (frattiniSubgroupAut N a)))
  have hq : q * s = 2 ^ (9 - Group.rank N) := by
    have h := card_automorphismDisplacement_range_mul_fixed (frattiniSubgroupAut N a)
    rw [hs', hΦ] at h
    exact h
  have hq' : q = 2 ^ (9 - Group.rank N) / 2 ^ j := by
    rw [← hq, hs, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  have hK : Nat.card ((Subgroup.centralizer ({a} : Set (MulAut N))).subgroupOf f.ker) ≤ s ^ d * q ^ k := by
    obtain ⟨g, w, hg, hgen⟩ := exists_binary_ternary_frattini_lang_generators_of_moving_finrank hp a ha e hm
    have hc := card_frattini_kernel_centralizer_le_of_fixed_and_lang_orbit_generators a 3 g w hg hgen
    rw [Nat.card_fin, Nat.card_fin] at hc
    exact hc
  have hInv :
      Nat.card {b : MulAut Q // b ^ 2 = 1 ∧ b * u = u⁻¹ * b} = Nat.card (BinaryInverters α) := by
    rw [← card_binary_mulAut_inverters_eq A]
    apply Nat.card_congr ((MulAut.congr e).toEquiv.subtypeEquiv ?_)
    intro b
    change (b ^ 2 = 1 ∧ b * u = u⁻¹ * b) ↔
      (MulAut.congr e b ^ 2 = 1 ∧ MulAut.congr e b * MulAut.congr e u =
        (MulAut.congr e u)⁻¹ * MulAut.congr e b)
    simp only [← map_pow, ← map_one (MulAut.congr e), ← map_inv, ← map_mul,
      (MulAut.congr e).injective.eq_iff]
  have hb := card_inverters_le_of_hom f a
  rw [hInv] at hb
  let ρ := ternaryMovingRotation α hα
  have hM := card_moving_inverters_le ρ (ternaryMovingRotation_cube α hα)
    (ternaryMovingRotation_free α hα) k hk hk' hm
  have hB := (card_binary_inverters_le_involutionSum_mul_moving α hα).trans
    (Nat.mul_le_mul_left _ hM)
  change Nat.card (BinaryInverters α) ≤ binaryInvolutionSum d * movingInverterCap k at hB
  have hd : d ≤ 9 := by omega
  have hj' : j ≤ 9 := by omega
  have hF' : 2 ^ j * 2 ^ d ≤ 32 := by rwa [hprod, hs] at hF
  have hdim' : d + 2 * k = Group.rank N := by omega
  have hnum := joint_lang_inverter_arithmetic ⟨Group.rank N, by omega⟩ ⟨d, by omega⟩
    ⟨j, by omega⟩ ⟨k, by omega⟩ hk hdim' hj hF'
  refine (Nat.mul_le_mul_right _ (hb.trans (Nat.mul_le_mul hB hK))).trans ?_
  rw [hprod, hs, hq']
  exact hnum

private def order512RotationCap (r : ℕ) : ℕ :=
  (3 ^ (r / 2 + (r / 2).factorial.factorization 3) - 1) / 2

private def order512DihedralWeight (r : ℕ) : ℕ :=
  order512RotationCap r * order512JointInverterCap r / 3

private theorem gWith_order3072_dihedral_fixed_kernel_le
    (N : FiniteGrp.{0}) (hN : Nat.card N = 512) :
    gWith (HasAtMostFixedDihedralRotation N 32) 3072 ≤ order512DihedralWeight (Group.rank N) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
  have hN' : Nat.card N = 2 ^ 9 := hN
  have hdiv := card_sylow_three_frattini_image_dvd_three_pow_frattini (IsPGroup.of_card hN') P
  have hP : (Nat.card P - 1) / 2 ≤ order512RotationCap (Group.rank N) := by
    have hcard := Nat.le_of_dvd (by positivity) hdiv
    unfold order512RotationCap
    omega
  have h := three_mul_gWith_atMostFixed_dihedral_rotation_le N hN' (by decide : 32 < 2 ^ 9) P hP
    (card_order512_joint_inverters_le hN)
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
  rw [hN, show 512 * 6 = 3072 by decide] at h
  simpa only [Nat.mul_comm _ 3] using h

private theorem order512_rank_six_classes_le :
    gWith (fun N => Group.rank N = 6) 512 ≤ 765880465166 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![fun N => Group.rank N = 6 ∧ frattini N ≤ Subgroup.center N, RankSixNoncentralFrattini]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 512) (P := fun N => Group.rank N = 6) (by
    intro N _ hr
    by_cases hΦ : frattini N ≤ Subgroup.center N
    · exact ⟨0, hr, hΦ⟩
    · exact ⟨1, hr, hΦ⟩)
  rw [Fin.sum_univ_two] at h
  have hC : gWith (F 0) 512 ≤ 73782556430 :=
    (order512_central_frattini_rank_classes_le 6 (by decide)).trans_eq (by decide +kernel)
  exact h.trans ((Nat.add_le_add hC order512_rank_six_noncentral_frattini_classes_le).trans_eq (by decide))

/-- At most 19,826,133,155,221,995,520 dihedral classes at order 3072 have
rank-six kernels of order 512 and at most 32 rotation-fixed elements. -/
theorem gWith_order3072_rank_six_dihedral_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 512 ∧ Group.rank N = 6 ∧
      HasAtMostFixedDihedralRotation N 32 E) 3072 ≤ 19826133155221995520 := by
  have h := gWith_by_restricted_kernel_le (fun N => Group.rank N = 6)
    (fun N E => HasAtMostFixedDihedralRotation N 32 E) 512 3072 (order512DihedralWeight 6)
    (fun N N' E e h => hasAtMostFixedDihedralRotation_changeKernel N N' E e h) (by
      intro N hN hr
      simpa only [hr] using gWith_order3072_dihedral_fixed_kernel_le N hN)
  exact h.trans ((Nat.mul_le_mul_right _ order512_rank_six_classes_le).trans_eq (by decide +kernel))

private theorem order512_rank_seven_classes_le :
    gWith (fun N => Group.rank N = 7) 512 ≤ 34899688943 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![fun N => Group.rank N = 7 ∧ frattini N ≤ Subgroup.center N, RankSevenNoncentralFrattini]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 512) (P := fun N => Group.rank N = 7) (by
    intro N _ hr
    by_cases hΦ : frattini N ≤ Subgroup.center N
    · exact ⟨0, hr, hΦ⟩
    · exact ⟨1, hr, hΦ⟩)
  rw [Fin.sum_univ_two] at h
  have hC : gWith (F 0) 512 ≤ 539950575 :=
    (order512_central_frattini_rank_classes_le 7 (by decide)).trans_eq (by decide +kernel)
  exact h.trans ((Nat.add_le_add hC order512_rank_seven_noncentral_frattini_classes_le).trans_eq (by decide))

private theorem order512_high_rank_classes_le {r : ℕ} (hr : 8 ≤ r) (hr' : r ≤ 9) :
    gWith (fun N => Group.rank N = r) 512 ≤ order512CentralFrattiniRankBound r :=
  (Higman.gWith_le_of_order_cover (fun N hN h => ⟨h, order512_high_rank_central_frattini N hN (h ▸ hr)⟩)).trans
    (order512_central_frattini_rank_classes_le r hr')

/-- The three dihedral rotation families together contribute at most
24,776,892,600,407,179,264 classes at order 3072. -/
theorem gWith_order3072_dihedral_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 512 ∧
      HasAtMostFixedDihedralRotation N 32 E) 3072 ≤ 24776892600407179264 := by
  let P (N E : FiniteGrp.{0}) := HasAtMostFixedDihedralRotation N 32 E
  let Q (r : Fin 10) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 512 ∧ Group.rank N = r.val ∧ P N E
  let caps : Fin 10 → ℕ := ![0, 0, 15120465920, 114894569472, 8429074644992,
    3605191301359, 765880465166, 34899688943, 1127782, 5122]
  have hQ (r : Fin 10) : gWith (Q r) 3072 ≤
      gWith (fun N => Group.rank N = r.val) 512 * order512DihedralWeight r.val := by
    apply gWith_by_restricted_kernel_le _ P 512 3072 (order512DihedralWeight r.val)
    · exact fun N N' E e h => hasAtMostFixedDihedralRotation_changeKernel N N' E e h
    · intro N hN hr
      rw [← hr]
      exact gWith_order3072_dihedral_fixed_kernel_le N hN
  have hK (r : Fin 10) :
      gWith (fun N => Group.rank N = r.val) 512 ≤ caps r ∨ order512DihedralWeight r.val = 0 := by
    fin_cases r
    · exact Or.inr (by decide +kernel)
    · exact Or.inr (by decide +kernel)
    · exact Or.inl order512_rank_two_classes_le
    · exact Or.inl order512_rank_three_le
    · exact Or.inl order512_rank_four_le
    · exact Or.inl order512_rank_five_classes_le
    · exact Or.inl order512_rank_six_classes_le
    · exact Or.inl order512_rank_seven_classes_le
    · exact Or.inl ((order512_high_rank_classes_le (r := 8) (by decide) (by decide)).trans_eq (by decide +kernel))
    · exact Or.inl ((order512_high_rank_classes_le (r := 9) (by decide) (by decide)).trans_eq (by decide +kernel))
  calc
    _ ≤ ∑ r, gWith (Q r) 3072 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      rintro E _ ⟨N, hN, hP⟩
      have hr := (card_frattini_of_two_pow_card (n := 9) hN).1
      exact ⟨⟨Group.rank N, by omega⟩, N, hN, rfl, hP⟩
    _ ≤ ∑ r, caps r * order512DihedralWeight r.val := Finset.sum_le_sum fun r _ => by
      refine (hQ r).trans ?_
      rcases hK r with h | h
      · exact Nat.mul_le_mul_right _ h
      · rw [h, mul_zero, mul_zero]
    _ = _ := by decide +kernel

/-- The order-3072 class bound now requires only the order-1024 count. -/
theorem order3072_le_two_pow67_of_order1024 (h1024 : g 1024 ≤ 2 ^ 56) : g 3072 ≤ 2 ^ 67 := by
  apply order3072_le_two_pow67_of_other_dihedral_ranks h1024
  refine (Higman.gWith_le_of_order_cover ?_).trans (gWith_order3072_dihedral_le.trans (by decide))
  rintro E _ ⟨N, hN, _, h⟩
  exact ⟨N, hN, h⟩

end Erdos1160

/-- info: 'Erdos1160.gWith_order3072_rank_six_dihedral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order3072_rank_six_dihedral_le

/-- info: 'Erdos1160.order3072_le_two_pow67_of_order1024' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order3072_le_two_pow67_of_order1024
