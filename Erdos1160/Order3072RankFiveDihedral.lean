module

public import Erdos1160.Order3072MixedSylow
public import Erdos1160.DihedralBoundedFixedRotationCount
import Erdos1160.BinaryInvolutionSum
import Erdos1160.FrattiniImageSylowThree
import Erdos1160.Order512CentralFrattiniWeighted
import Erdos1160.Order512RankFiveBudget
import Erdos1160.Order512RankFiveFourTwoTwoFrattini
import Erdos1160.PointwiseFrattiniRotationCentralizer
import Erdos1160.RestrictedKernelCount
import all Erdos1160.BinaryTernaryInverterSplit
import all Erdos1160.OrderSixtyFourFrattiniInverters

/-!
# Rank-five dihedral kernels at order 3072

The moving dimension of a rotation is two or four. Its fixed-point
count bounds the possible reflection actions in each case. Three
reflection markings then reduce the joint count of actions and squares.
-/

@[expose] public section

namespace Erdos1160

private theorem card_binary_inverters_fixed_three_le
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    (a : V ≃ₗ[ZMod 2] V) (ha : a ^ 3 = 1)
    (hF : Module.finrank (ZMod 2) (ternaryFixed a) = 3) :
    Nat.card (BinaryInverters a) ≤ 22 * Nat.card (BinaryInverters (ternaryMovingRotation a ha)) := by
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
  have hdim : Module.finrank (ZMod 2) F = 3 := hF
  have hI : Nat.card I ≤ 22 := by
    rw [he, ← show binaryInvolutionSum 3 = 22 by decide +kernel, ← hdim]
    exact card_binary_involutive_linear_equiv_le_involutionSum
  exact hc.trans (Nat.mul_le_mul_right _ hI)

private theorem card_rank_five_joint_inverters_le
    {N : Type*} [Group N] [Finite N] (hN : Nat.card N = 512) (hr : Group.rank N = 5)
    (a : MulAut N) (ha : orderOf a = 3) (hF : Nat.card {x : N // a x = x} ≤ 32) :
    Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧
      b * a = a⁻¹ * b} * Nat.card {x : N // a x = x} ≤ 2162688 := by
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
  have hdim : Module.finrank (ZMod 2) V = 5 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hr]
  have hΦ : Nat.card (frattini N) = 16 := by
    rw [(card_frattini_of_two_pow_card (n := 9) hN).2, hr]
    rfl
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
  change d + m = 5 at hsplit
  have hmov := ternary_moving_finrank_eq_two_or_four α hα hαne hdim.le
  change m = 2 ∨ m = 4 at hmov
  have hLift {k : ℕ} (hk : k = 1 ∨ k = 2) (hm : m = 2 * k) :
      Nat.card ((Subgroup.centralizer ({a} : Set (MulAut N))).subgroupOf f.ker) ≤ s ^ d * 16 ^ k := by
    obtain ⟨g, w, hg, hgen⟩ := exists_binary_ternary_frattini_generators hp a ha e hk hm
    have hc := card_frattini_kernel_centralizer_le_of_orbit_generators a 3 g w hg hgen
    rw [Nat.card_fin, Nat.card_fin, hΦ] at hc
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
  let : Module.Finite (ZMod 2) M := Module.Finite.of_finite
  have hρ := ternaryMovingRotation_cube α hα
  have hρfree := ternaryMovingRotation_free α hα
  refine (Nat.mul_le_mul_right _ hb).trans ?_
  rcases hmov with hm | hm
  · have hd : d = 3 := by omega
    have hs : s ≤ 4 := by
      rw [hprod, hd, show (2 : ℕ) ^ 3 = 8 by decide] at hF
      omega
    have hK := hLift (Or.inl rfl : 1 = 1 ∨ 1 = 2) hm
    rw [hd] at hK
    have hK' : _ ≤ 4 ^ 3 * 16 ^ 1 := hK.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hs 3))
    have hB := (card_binary_inverters_fixed_three_le α hα hd).trans
      (Nat.mul_le_mul_left _ (card_binary_inverters_le_three hρ hρfree hm))
    exact (Nat.mul_le_mul (Nat.mul_le_mul hB hK') hF).trans (by decide)
  · have hd : d = 1 := by omega
    have hB := card_binary_inverters_le_thirty_of_moving_finrank α hα hd.le hm
    let F : Subgroup (frattini N) := {
      carrier := {x | a (x : N) = (x : N)}
      one_mem' := map_one a
      mul_mem' := by
        intro x y hx hy
        change a (x : N) = (x : N) at hx
        change a (y : N) = (y : N) at hy
        change a ((x : N) * (y : N)) = (x : N) * (y : N)
        rw [map_mul, hx, hy]
      inv_mem' := by
        intro x hx
        change a (x : N) = (x : N) at hx
        change a (x : N)⁻¹ = (x : N)⁻¹
        rw [map_inv, hx] }
    by_cases hs : s = 16
    · have htop : F = ⊤ := (F.card_eq_iff_eq_top).mp (hs.trans hΦ.symm)
      have hpoint (x : frattini N) : a (x : N) = (x : N) :=
        show x ∈ F from htop.symm ▸ Subgroup.mem_top x
      have hK := card_frattini_kernel_centralizer_le_of_pointwise hp a ha e hpoint
      change Nat.card ((Subgroup.centralizer ({a} : Set (MulAut N))).subgroupOf f.ker) ≤
        Nat.card (frattini N) ^ d at hK
      rw [hΦ, hd] at hK
      exact (Nat.mul_le_mul (Nat.mul_le_mul hB hK) hF).trans (by decide)
    · have hsdvd : s ∣ 2 ^ 4 := by
        have h := Subgroup.card_subgroup_dvd_card F
        rw [hΦ] at h
        exact h
      obtain ⟨j, hj, hcard⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hsdvd
      have hsmall : s ≤ 8 := by
        interval_cases j <;> first | exact hcard.trans_le (by decide) | exact (hs hcard).elim
      have hK := hLift (Or.inr rfl : 2 = 1 ∨ 2 = 2) hm
      rw [hd] at hK
      have hK' : _ ≤ 8 ^ 1 * 16 ^ 2 := hK.trans
        (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsmall 1))
      have hF' : Nat.card {x : N // a x = x} ≤ 16 := by
        rw [hprod, hd]
        omega
      exact (Nat.mul_le_mul (Nat.mul_le_mul hB hK') hF').trans (by decide)

private theorem gWith_order3072_rank_five_dihedral_fixed_kernel_le
    (N : FiniteGrp.{0}) (hN : Nat.card N = 512) (hr : Group.rank N = 5) :
    gWith (HasAtMostFixedDihedralRotation N 32) 3072 ≤ 2883584 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
  have hN' : Nat.card N = 2 ^ 9 := hN
  have hdiv := card_sylow_three_frattini_image_dvd_three_pow_frattini (IsPGroup.of_card hN') P
  have hthree : (3 : ℕ) ^ (5 / 2 + (5 / 2).factorial.factorization 3) = 9 := by decide +kernel
  rw [hr, hthree] at hdiv
  have hcard : Nat.card P ≤ 9 := Nat.le_of_dvd (by decide) hdiv
  have hP : (Nat.card P - 1) / 2 ≤ 4 := by omega
  have h := three_mul_gWith_atMostFixed_dihedral_rotation_le N hN' (by decide : 32 < 2 ^ 9) P hP
    (card_rank_five_joint_inverters_le hN hr)
  rw [hN, show 512 * 6 = 3072 by decide] at h
  omega

private theorem order512_rank_five_classes_le :
    gWith (fun N => Group.rank N = 5) 512 ≤ 3605191301359 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![fun N => Group.rank N = 5 ∧ frattini N ≤ Subgroup.center N, NoncentralFrattiniRank 5]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 512) (P := fun N => Group.rank N = 5) (by
    intro N _ hr
    by_cases hΦ : frattini N ≤ Subgroup.center N
    · exact ⟨0, hr, hΦ⟩
    · exact ⟨1, hr, hΦ⟩)
  rw [Fin.sum_univ_two] at h
  have hC : gWith (F 0) 512 ≤ 224716101871 :=
    (order512_central_frattini_rank_classes_le 5 (by decide)).trans_eq (by decide +kernel)
  have hN : gWith (F 1) 512 ≤ 3380475199488 :=
    (order512_rank_five_noncentral_frattini_le_add_mixed_four_two_two.trans
      (Nat.add_le_add_left order512_rank_five_four_two_two_noncentral_frattini_le _)).trans_eq (by decide)
  exact h.trans ((Nat.add_le_add hC hN).trans_eq (by decide))

/-- The rank-five dihedral family includes every rotation with at most
32 fixed elements and contributes at most 10,395,871,953,537,990,656 classes. -/
theorem gWith_order3072_rank_five_dihedral_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 512 ∧ Group.rank N = 5 ∧
      HasAtMostFixedDihedralRotation N 32 E) 3072 ≤ 10395871953537990656 :=
  (gWith_by_restricted_kernel_le (fun N => Group.rank N = 5)
    (fun N E => HasAtMostFixedDihedralRotation N 32 E) 512 3072 2883584
    (fun N N' E e h => hasAtMostFixedDihedralRotation_changeKernel N N' E e h)
    gWith_order3072_rank_five_dihedral_fixed_kernel_le).trans
      ((Nat.mul_le_mul_right _ order512_rank_five_classes_le).trans_eq (by decide))

/-- With the rank-five families counted, the order-3072 allowance requires
only the order-1024 count and the dihedral classes at the other ranks. -/
theorem order3072_le_two_pow67_of_other_dihedral_ranks
    (h1024 : g 1024 ≤ 2 ^ 56)
    (hRest : gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 512 ∧ Group.rank N ≠ 5 ∧
      HasAtMostFixedDihedralRotation N 32 E) 3072 ≤ 30147438602416291840) :
    g 3072 ≤ 2 ^ 67 := by
  let Q : Fin 5 → FiniteGrp.{0} → Prop :=
    ![HasNormalThree, fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G,
      ExtensionOfKernelOrder 128 (Equiv.Perm (Fin 4)),
      fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 512 ∧ Group.rank N = 5 ∧
        HasAtMostFixedDihedralRotation N 32 E,
      fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 512 ∧ Group.rank N ≠ 5 ∧
        HasAtMostFixedDihedralRotation N 32 E]
  have hD {G : FiniteGrp.{0}} {c : ℕ} (hc : c ≤ 32) (h : HasDihedralKernel512RotationFixed c G) :
      ∃ i : Fin 5, Q i G := by
    obtain ⟨N, hN, S, d, hfixed⟩ := h
    by_cases hr : Group.rank N = 5
    · exact ⟨3, N, hN, hr, S, d, hfixed.le.trans hc⟩
    · exact ⟨4, N, hN, hr, S, d, hfixed.le.trans hc⟩
  have h := Higman.gWith_le_sum_of_order_cover Q (n := 3072) (P := fun _ => True) (by
    intro G hG _
    by_cases h3 : HasNormalThree G
    · exact ⟨0, h3⟩
    by_cases h2 : HasNormalSylowTwo G
    · exact ⟨1, h2, h3⟩
    rcases order3072_mixed_sylow_cases G hG h2 h3 with h | h | h | h
    · exact ⟨2, h⟩
    · exact hD (by decide) h
    · exact hD (by decide) h
    · exact hD (by decide) h)
  have hg : g 3072 = gWith (fun _ => True) 3072 := by simp [g, gWith]
  rw [hg]
  refine h.trans ?_
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  have hNormal := normal_sylow_order3072_le.trans (Nat.mul_le_mul_left _ h1024)
  have hSym := gWith_order3072_symmetric_four_le
  have hFive := gWith_order3072_rank_five_dihedral_le
  change gWith HasNormalThree 3072 +
    (gWith (fun G => HasNormalSylowTwo G ∧ ¬ HasNormalThree G) 3072 +
      (gWith (ExtensionOfKernelOrder 128 (Equiv.Perm (Fin 4))) 3072 +
        (gWith (Q 3) 3072 + gWith (Q 4) 3072))) ≤ 2 ^ 67
  change gWith (Q 3) 3072 ≤ _ at hFive
  change gWith (Q 4) 3072 ≤ _ at hRest
  omega

end Erdos1160

/-- info: 'Erdos1160.gWith_order3072_rank_five_dihedral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order3072_rank_five_dihedral_le

/-- info: 'Erdos1160.order3072_le_two_pow67_of_other_dihedral_ranks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order3072_le_two_pow67_of_other_dihedral_ranks
