module

public import Erdos1160.DihedralDisplacementGluing
public import Erdos1160.DihedralRotationNormalizerCount
public import Erdos1160.TernaryMovingRotationCatalogue
public import Erdos1160.TernaryDisplacementInverterCount
import Erdos1160.TernaryDisplacementFixedIndex

/-! # Fixed-Frattini dihedral profiles with arbitrary moving rank -/

@[expose] public section

open CategoryTheory Finset GroupExtension Subgroup

namespace Erdos1160

/-- The binary kernel has a rotation with pointwise-fixed Frattini subgroup,
moving rank twice `x`, and intrinsic Frattini order `2 ^ w` on its displacement group. -/
def HasDihedralFixedFrattiniProfile (h x w : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ (h + 2 * x) ∧
    ∃ S : GroupExtension N G (DihedralGroup 3), ∃ d : S.DihedralLifts,
      (∀ y ∈ frattini N, S.conjAct d.rotation y = y) ∧
      Group.rank (displacementSubgroup (S.conjAct d.rotation)) = 2 * x ∧
      Nat.card (frattini (displacementSubgroup (S.conjAct d.rotation))) = 2 ^ w

private abbrev RotationInverters {M : Type*} [Group M] (a : MulAut M) :=
  {b : MulAut M // b ^ 2 = 1 ∧ b * a = a⁻¹ * b}

private theorem card_rotationInverters_congr {M N : Type*} [Group M] [Group N]
    (e : M ≃* N) (a : MulAut M) :
    Nat.card (RotationInverters a) = Nat.card (RotationInverters (MulAut.congr e a)) := by
  let f := MulAut.congr e
  apply Nat.card_congr (f.toEquiv.subtypeEquiv ?_)
  intro b
  change (b ^ 2 = 1 ∧ b * a = a⁻¹ * b) ↔ (f b ^ 2 = 1 ∧ f b * f a = (f a)⁻¹ * f b)
  simp only [← map_pow, ← map_one f, ← map_inv, ← map_mul, f.injective.eq_iff]

private theorem card_dihedral_actions_with_rotation_le {M : Type*} [Group M] [Finite M]
    (a : MulAut M) :
    Nat.card {φ : DihedralGroup 3 →* MulAut M // φ (DihedralGroup.r 1) = a} ≤
      Nat.card (RotationInverters a) := by
  let : Finite (MulAut M) :=
    Finite.of_injective (fun e : MulAut M => (e : M → M)) DFunLike.coe_injective
  let X := {φ : DihedralGroup 3 →* MulAut M // φ (DihedralGroup.r 1) = a}
  let s : DihedralGroup 3 := DihedralGroup.sr 0
  let r : DihedralGroup 3 := DihedralGroup.r 1
  have hs : s ^ 2 = 1 := by rw [pow_two, DihedralGroup.sr_mul_self]
  have hsr : s * r = r⁻¹ * s := by decide +kernel
  let code (φ : X) : RotationInverters a :=
    ⟨φ.val s, (map_pow φ.val s 2).symm.trans (hs ▸ map_one φ.val), by
      have hp := congrArg φ.val hsr
      simpa only [map_mul, map_inv, show φ.val r = a from φ.property] using hp⟩
  apply Nat.card_le_card_of_injective code
  intro φ ψ h
  have hS : φ.val s = ψ.val s := congrArg Subtype.val h
  have hR : φ.val r = ψ.val r := φ.property.trans ψ.property.symm
  have hrot (i : ZMod 3) : φ.val (DihedralGroup.r i) = ψ.val (DihedralGroup.r i) := by
    have hr : r ^ i.val = DihedralGroup.r i := by
      rw [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val]
    rw [← hr, map_pow, map_pow, hR]
  apply Subtype.ext
  apply MonoidHom.ext
  rintro (i | i)
  · exact hrot i
  · have hi : DihedralGroup.sr i = s * DihedralGroup.r i := by
      rw [DihedralGroup.sr_mul_r, zero_add]
    rw [hi, map_mul, map_mul, hS, hrot]

set_option maxHeartbeats 700000 in
/-- The group class is determined by a marked normalizer, a displacement
rotation model, a reflection reversing that rotation, and a kernel gluing map. -/
theorem gWith_dihedral_fixed_frattini_profile_le (h x w : ℕ) :
    gWith (HasDihedralFixedFrattiniProfile h x w) (2 ^ (h + 2 * x) * 6) ≤
      (2 ^ (h + 1) - 1) * g (2 ^ (h + 1)) * 2 ^ (w * x * x) *
        Higman.gaussProduct (2 * x) x * 2 ^ (w * h) := by
  classical
  obtain ⟨c, hc, P, χ, hP, hcover⟩ := DihedralLifts.exists_rotationNormalizer_marked_cover h
  obtain ⟨B, hB, hBfree⟩ := exists_fixedFree_binary_cube_one x
  let T (j : Fin c) := dihedralRotations ⋊[dihedralNormalizerAction (χ j)] (P j)
  let _ (j : Fin c) : Finite (T j) :=
    Finite.of_equiv (dihedralRotations × P j) SemidirectProduct.equivProd.symm
  let p (j : Fin c) : T j →* DihedralGroup 3 := dihedralNormalizerQuotient (χ j)
  have hT (j : Fin c) : Nat.card (T j) = 6 * 2 ^ h := by
    rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, (hP j).1,
      Nat.card_zpowers, DihedralGroup.orderOf_r_one, pow_succ]
    omega
  have hpSurj (j : Fin c) : Function.Surjective (p j) := by
    have hrot (i : ZMod 3) : DihedralGroup.r i ∈ (p j).range := by
      have hi : DihedralGroup.r i ∈ dihedralRotations := by
        simpa only [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val] using
          dihedralRotations.pow_mem (mem_zpowers (DihedralGroup.r 1)) i.val
      refine ⟨⟨⟨_, hi⟩, 1⟩, ?_⟩
      change DihedralGroup.r i * (χ j 1 : DihedralGroup 3) = _
      rw [map_one, Subgroup.coe_one, mul_one]
    obtain ⟨y, hy⟩ := (hP j).2 ⟨DihedralGroup.sr 0, mem_zpowers _⟩
    have href : DihedralGroup.sr 0 ∈ (p j).range := by
      refine ⟨⟨1, y⟩, ?_⟩
      change (1 : DihedralGroup 3) * (χ j y : DihedralGroup 3) = _
      rw [hy, one_mul]
    exact MonoidHom.range_eq_top.mp (eq_top_iff.mpr (by
      rintro (i | i) _
      · exact hrot i
      · simpa only [DihedralGroup.sr_mul_r, zero_add] using (p j).range.mul_mem href (hrot i)))
  let Q := Higman.FixedTargetRotationModels B w
  let size := Higman.gaussProduct (2 * x) x
  let R := {i : Q // Nat.card (frattini (Higman.HG i.val.val)) = 2 ^ w ∧
    Nat.card (RotationInverters (Higman.fixedTargetRotationModelAction i)) ≤ size}
  let M (i : R) := Higman.HG i.val.val.val
  let r (i : R) : MulAut (M i) := Higman.fixedTargetRotationModelAction i.val
  let _ (i : R) : Finite (M i) := Finite.of_equiv _ (Higman.equivProd i.val.val.val).symm
  let _ (i : R) : Finite (MulAut (M i)) :=
    Finite.of_injective (fun e : MulAut (M i) => (e : M i → M i)) DFunLike.coe_injective
  let _ (i : R) : Finite (DihedralGroup 3 →* MulAut (M i)) :=
    Finite.of_injective (fun f : DihedralGroup 3 →* MulAut (M i) => (f : DihedralGroup 3 → MulAut (M i)))
      DFunLike.coe_injective
  let A (i : R) := {φ : DihedralGroup 3 →* MulAut (M i) // φ (DihedralGroup.r 1) = r i}
  let J (j : Fin c) (i : R) := frattini (M i) →* (p j).ker
  let _ (j : Fin c) (i : R) : Finite (J j i) :=
    Finite.of_injective (fun f : J j i => (f : frattini (M i) → (p j).ker)) DFunLike.coe_injective
  let I := Σ j : Fin c, Σ i : R, A i × J j i
  let model (k : I) :=
    let _ : Finite (M k.2.1 ⋊[k.2.2.1.val.comp (p k.1)] T k.1) :=
      Finite.of_equiv (M k.2.1 × T k.1) SemidirectProduct.equivProd.symm
    cls (FiniteGrp.of (dihedralDisplacementGluing k.2.2.1.val (p k.1)
      ((p k.1).ker.subtype.comp k.2.2.2)))
  have hmodels : classesWith (HasDihedralFixedFrattiniProfile h x w) (2 ^ (h + 2 * x) * 6) ⊆
      Set.range model := by
    rintro _ ⟨G, ⟨_, N, hN, S, d, hfix, hr, hw⟩, rfl⟩
    let a := S.conjAct d.rotation
    have ha3 : a ^ 3 = 1 := by
      change S.conjAct d.rotation ^ 3 = 1
      rw [← map_pow, d.rotation_cube, map_one]
    have hpg : IsPGroup 2 N := IsPGroup.of_card hN
    have hfixed : Nat.card (a.toMonoidHom.eqLocus (MonoidHom.id N)) = 2 ^ h := by
      have hh := card_fixed_mul_two_pow_displacement_rank hpg a ha3 hfix
      rw [hr, hN, pow_add] at hh
      exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos _) hh
    obtain ⟨j, eT, hp⟩ := hcover d hfixed
    obtain ⟨k, u, hu⟩ :=
      Higman.exists_displacementSubgroup_fixedTargetRotationModel hpg a ha3 hfix hr hw B hB hBfree
    have huAct : MulAut.congr u (Higman.fixedTargetRotationModelAction k) =
        displacementSubgroupAction a := by
      apply MulEquiv.ext
      intro y
      have hy := hu (u.symm y)
      rw [u.apply_symm_apply] at hy
      exact hy
    have hI' : Nat.card (RotationInverters (Higman.fixedTargetRotationModelAction k)) ≤ size := by
      rw [card_rotationInverters_congr u, huAct]
      exact card_displacementSubgroup_inverters_le_gaussProduct hpg a ha3 hfix hr
    let i : R := ⟨k, (card_frattini_mulEquiv u).trans hw, hI'⟩
    let eM : d.rotationDisplacementImage ≃* M i := d.displacementSubgroupEquivImage.symm.trans u.symm
    obtain ⟨φ, glue, _, hφ, ⟨v⟩⟩ :=
      d.exists_dihedralDisplacementGluing_ker_rotation hpg hfix eM eT (p j) hp
    have heM : d.displacementSubgroupEquivImage.trans eM = u.symm := by
      apply MulEquiv.ext
      intro y
      change u.symm (d.displacementSubgroupEquivImage.symm (d.displacementSubgroupEquivImage y)) =
        u.symm y
      rw [MulEquiv.symm_apply_apply]
    have hmark : φ (DihedralGroup.r 1) = r i := by
      have hconj := congrArg (fun e : displacementSubgroup a ≃* M i =>
        MulAut.congr e (displacementSubgroupAction a)) heM
      refine hφ.trans (hconj.trans ?_)
      change (MulAut.congr u).symm (displacementSubgroupAction a) =
        Higman.fixedTargetRotationModelAction k
      exact (congrArg (MulAut.congr u).symm huAct).symm.trans
        ((MulAut.congr u).symm_apply_apply _)
    exact ⟨⟨j, i, ⟨φ, hmark⟩, glue⟩, ((cls_eq_iff G _).2 ⟨v⟩).symm⟩
  have hR : Nat.card R ≤ 2 ^ (w * x * x) :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      (Higman.card_fixedTargetRotationModels_le B hB hBfree)
  have hA (i : R) : Nat.card (A i) ≤ size :=
    (card_dihedral_actions_with_rotation_le (r i)).trans i.property.2
  have hJ (j : Fin c) (i : R) : Nat.card (J j i) ≤ 2 ^ (w * h) := by
    calc
      _ ≤ (2 ^ h) ^ Group.rank (frattini (M i)) :=
        card_frattini_gluing_ker_homs_le (p j) (hpSurj j) (hT j)
      _ ≤ (2 ^ h) ^ w := Nat.pow_le_pow_right (Nat.two_pow_pos _)
        (rank_le_of_card_two_pow _ i.property.1)
      _ = _ := by rw [← pow_mul, Nat.mul_comm h w]
  let : Fintype R := Fintype.ofFinite R
  let bnd := size * 2 ^ (w * h)
  have hrow (j : Fin c) : Nat.card (Σ i : R, A i × J j i) ≤ 2 ^ (w * x * x) * bnd := by
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _ : R, bnd := sum_le_sum fun i _ => by
        rw [Nat.card_prod]
        exact Nat.mul_le_mul (hA i) (hJ j i)
      _ = Nat.card R * bnd := by simp [Nat.card_eq_fintype_card]
      _ ≤ _ := Nat.mul_le_mul_right _ hR
  have hI : Nat.card I ≤ c * (2 ^ (w * x * x) * bnd) := by
    rw [Nat.card_sigma]
    calc
      _ ≤ ∑ _ : Fin c, 2 ^ (w * x * x) * bnd := sum_le_sum fun j _ => hrow j
      _ = _ := by simp
  calc
    _ ≤ Nat.card I := (Set.ncard_le_ncard hmodels (Set.finite_range model)).trans
      (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective)
    _ ≤ ((2 ^ (h + 1) - 1) * g (2 ^ (h + 1))) * (2 ^ (w * x * x) * bnd) :=
      hI.trans (Nat.mul_le_mul_right _ hc)
    _ = _ := by simp only [bnd, size, Nat.mul_assoc]

end Erdos1160

/-- info: 'Erdos1160.gWith_dihedral_fixed_frattini_profile_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_dihedral_fixed_frattini_profile_le
