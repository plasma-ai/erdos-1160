module

public import Erdos1160.MixedQuadraticDihedralCount
public import Erdos1160.MixedQuadraticDihedralWeights
public import Erdos1160.BinaryTernaryJointInvertersUniform
public import Erdos1160.MixedDihedralFixedSquareBound

import all Erdos1160.ClassTwoKernelRankCount
import Erdos1160.DihedralFrattiniReflectionCount
import Erdos1160.HigmanTernaryQuadraticSpectralBound
import Erdos1160.HigmanThirdLayerRankOneUnion

/-! # The mixed dihedral count by rank and moving dimension -/

@[expose] public section

open Finset GroupExtension

namespace Erdos1160.Higman

private theorem mixed_quadratic_fixed_finrank {d k : ℕ} (A : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2))
    (hA : A ^ 3 = 1) (hk : Module.finrank (ZMod 2) (ternaryMoving A) = 2 * k) :
    Module.finrank (ZMod 2) (ternaryFixed A) = d - 2 * k := by
  have h := ternaryFixed_finrank_add_moving A hA
  rw [hk, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  omega

private theorem mixed_quadratic_fixed_rotation_fibre_le {d z k : ℕ}
    (A : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2)) (hA : A ^ 3 = 1)
    (hk : Module.finrank (ZMod 2) (ternaryMoving A) = 2 * k)
    (b : Idx d → Fin z → ZMod 2) (hb : Spans b) (a : MulAut (HG b))
    (ha : orderOf a = 3) (hAa : ∀ x : HG b, (a x).v = A x.v) :
    gWith (fun E => ∃ S : GroupExtension (HG b) E (DihedralGroup 3),
      ∃ l : S.DihedralLifts, S.conjAct l.rotation = a) (Nat.card (HG b) * 6) ≤
        min (binaryInvolutionSum (d - 2 * k) * gaussProduct (2 * k) k *
          2 ^ (z * max (d - 2 * k + 1) k + (d - 2 * k)))
          (4 * (d + 1) * 2 ^ ((d + z + d) ^ 2 / 8) * 2 ^ (d + z)) := by
  let N := HG b
  let : Finite N := Finite.of_equiv _ (equivProd b).symm
  have hN := card_HG b
  have hrank := rank_HG_of_spans hb
  apply le_min
  · have hp : IsPGroup 2 N := IsPGroup.of_card hN
    obtain ⟨f, j, t, hf, hj, _, hfQ, _, _, hcount⟩ :=
      card_binary_joint_inverters_le_profile_with_fixed_points hN a ha
    obtain ⟨e, he⟩ := exists_higman_frattini_first_coordinates hb
    have hfix : Nat.card {x : N ⧸ frattini N // frattiniQuotientMulAut N a x = x} =
        Nat.card (ternaryFixed A) := by
      apply Nat.card_congr ((e.toEquiv.trans Multiplicative.toAdd).subtypeEquiv ?_)
      intro q
      rw [mem_ternaryFixed_iff]
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (frattini N) q
      change frattiniQuotientMulAut N a (QuotientGroup.mk x) = QuotientGroup.mk x ↔
        A (e (QuotientGroup.mk x)).toAdd = (e (QuotientGroup.mk x)).toAdd
      rw [frattiniQuotientMulAut_apply_mk, ← e.injective.eq_iff, he, he, hAa]
      exact ⟨fun h => congrArg Multiplicative.toAdd h, congrArg Multiplicative.ofAdd⟩
    rw [hfix, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod,
      mixed_quadratic_fixed_finrank A hA hk] at hfQ
    have heq : d - 2 * k = f := Nat.pow_right_injective Nat.prime_two.one_lt hfQ
    have hle : 2 * k ≤ d := by
      have h := Submodule.finrank_le (ternaryMoving A)
      rwa [hk, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    rw [hrank] at hf hj hcount
    have ht : t = k := by omega
    subst t
    subst f
    have hz : d + z - d = z := by omega
    rw [hz] at hj hcount
    have hdiv : (2 : ℕ) ^ z / 2 ^ j = 2 ^ (z - j) := by
      calc
        _ = (2 ^ (z - j) * 2 ^ j) / 2 ^ j := by rw [← pow_add, Nat.sub_add_cancel hj]
        _ = _ := Nat.mul_div_cancel _ (Nat.two_pow_pos _)
    refine (gWith_dihedral_fixed_rotation_frattini_le N hp a).trans (hcount.trans ?_)
    rw [hdiv, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
      mul_assoc (binaryInvolutionSum (d - 2 * k) * gaussProduct (2 * k) k), ← pow_add]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_right Nat.two_pos
    let f := d - 2 * k
    let p := max (f + 1) k
    have hsum : j * (f + 1) + (z - j) * k ≤ z * p := calc
      _ ≤ j * p + (z - j) * p := Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _))
        (Nat.mul_le_mul_left _ (le_max_right _ _))
      _ = _ := by rw [← Nat.add_mul, Nat.add_sub_of_le hj]
    change j * f + (z - j) * k + (j + f) ≤ z * p + f
    rw [Nat.mul_add, mul_one] at hsum
    omega
  · have h := gWith_dihedralLifts_fixed_rotation_fixed_square_le N hN a
    change Group.rank N = d at hrank
    simpa only [hrank] using h

private theorem mixed_quadratic_marked_invariant_kernels_le {d z k : ℕ}
    (A : (Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2)) (hA : A ^ 3 = 1) (hk : 0 < k)
    (hm : Module.finrank (ZMod 2) (ternaryMoving A) = 2 * k) :
    Nat.card (InvariantQuadraticKernel d z A.toAddEquiv) ≤
      2 ^ (z * (if 7 ≤ d then min (d * (max (d - 2 * k) k + 1) / 2)
        ((d + 1).choose 2 - (2 * d - 2)) else d * (max (d - 2 * k) k + 1) / 2)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f := d - 2 * k
  have hf := mixed_quadratic_fixed_finrank A hA hm
  have hfixed : Module.finrank (ZMod 2)
      (A.toAddEquiv.toAddMonoidHom.toZModLinearMap 2 - LinearMap.id).ker = f := hf
  have hkd : 2 * k ≤ d := by
    have h := Submodule.finrank_le (ternaryMoving A)
    rwa [hm, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  have hspectral (μ : AlgebraicClosure (ZMod 2)) :
      Module.finrank (AlgebraicClosure (ZMod 2))
        (Module.End.eigenspace ((quadraticCoordinateEquiv A.toAddEquiv).toLinearMap.baseChange
          (AlgebraicClosure (ZMod 2))) μ) ≤ d * (max f k + 1) / 2 := by
    have h := two_mul_finrank_quadraticEigenspace_le A.toAddEquiv μ
    dsimp only at h
    rw [hfixed, show (d - f) / 2 = k by dsimp [f]; omega] at h
    omega
  apply card_binary_invariant_quotients_le_pow_of_eigenspace_cap (E := AlgebraicClosure (ZMod 2))
    (quadraticCoordinateEquiv A.toAddEquiv)
  intro μ
  split
  · rename_i hd
    apply le_min (hspectral μ)
    let T : ((Fin d → ZMod 2) ≃ₗ[ZMod 2] (Fin d → ZMod 2)) →*
        Multiplicative (AddAut (Fin d → ZMod 2)) :=
      { toFun := fun v => Multiplicative.ofAdd v.toAddEquiv
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    have hpow : Multiplicative.ofAdd A.toAddEquiv ^ 3 = 1 := by
      change (T A) ^ 3 = 1
      rw [← map_pow, hA, map_one]
    have h := finrank_ternary_quadraticEigenspace_le hd hk A.toAddEquiv hpow
      (by rw [hfixed]; dsimp [f]; omega) μ
    simpa only [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm d (d + 1)] using h
  · exact hspectral μ

/-- The contribution at one binary rank is bounded by the sum of the
weights for the possible positive half moving dimensions. -/
theorem gWith_mixed_odd_three_central_square_core_le_profile {n d : ℕ} (hd : d ≤ n) :
    gWith (HasMixedOddThreeCentralSquareCore n d) (2 ^ n * 6) ≤
      ∑ k ∈ Icc 1 (d / 2), mixedQuadraticDihedralWeight n d k := by
  classical
  obtain ⟨I, A, hA, hcover⟩ := exists_quadratic_dihedral_rotation_cover d
  let : Fintype I := Fintype.ofFinite I
  let B (i : I) := mixedQuadraticDihedralFibreWeight n d i.val.val
  have hB (i : I) (b : Idx d → Fin (n - d) → ZMod 2) (hb : Spans b) (a : MulAut (HG b))
      (ha : orderOf a = 3) (hAa : ∀ x : HG b, (a x).v = A i x.v) :
      gWith (fun E => ∃ S : GroupExtension (HG b) E (DihedralGroup 3),
        ∃ l : S.DihedralLifts, S.conjAct l.rotation = a) (Nat.card (HG b) * 6) ≤ B i := by
    have hf := mixed_quadratic_fixed_rotation_fibre_le (A i) (hA i).2.1 (hA i).2.2 b hb a ha hAa
    rw [Nat.add_sub_of_le hd] at hf
    simpa only [B, mixedQuadraticDihedralFibreWeight, pow_add, mul_assoc] using hf
  apply (gWith_mixed_odd_three_central_square_core_le_marked_sum hd
    (fun i => (A i).toAddEquiv) B hcover hB).trans
  apply sum_le_sum_of_injOn (fun i : I => i.val.val)
  · intro i _ j _ hij
    exact Subtype.ext (Fin.ext hij)
  · intro k hk
    obtain ⟨i, _, rfl⟩ := mem_image.mp hk
    exact mem_Icc.mpr ⟨(hA i).1, Nat.le_of_lt_succ i.val.isLt⟩
  · intro i _
    exact Nat.mul_le_mul_right _
      (mixed_quadratic_marked_invariant_kernels_le (A i) (hA i).2.1 (hA i).1 (hA i).2.2)
  · exact fun _ _ _ => Nat.zero_le _

/-- The profile sum bounds the mixed odd-part-three groups with a central
elementary square core, without a restriction on the binary rank. -/
theorem gWith_mixed_odd_three_central_square_core_le_profile_sum (n : ℕ) :
    gWith (fun E => ∃ d, HasMixedOddThreeCentralSquareCore n d E) (2 ^ n * 6) ≤
      mixedQuadraticDihedralProfileSum n := by
  classical
  let Q (d : Fin (n + 1)) := HasMixedOddThreeCentralSquareCore n d.val
  have hcover (E : FiniteGrp.{0}) (_ : Nat.card E = 2 ^ n * 6)
      (h : ∃ d, HasMixedOddThreeCentralSquareCore n d E) : ∃ d, Q d E := by
    obtain ⟨d, htwo, hthree, P, hcard, hrank, hcentral⟩ := h
    have hd : d ≤ n := hrank ▸ rank_le_of_card_two_pow (P : Subgroup E).normalCore hcard
    exact ⟨⟨d, Nat.lt_succ_of_le hd⟩, htwo, hthree, P, hcard, hrank, hcentral⟩
  apply (gWith_le_sum_of_order_cover Q hcover).trans
  let F (d : ℕ) := ∑ k ∈ Icc 1 (d / 2), mixedQuadraticDihedralWeight n d k
  calc
    _ ≤ ∑ d : Fin (n + 1), F d.val := sum_le_sum fun d _ =>
      gWith_mixed_odd_three_central_square_core_le_profile (Nat.le_of_lt_succ d.isLt)
    _ = ∑ d ∈ range (n + 1), F d := Fin.sum_univ_eq_sum_range _ _
    _ = _ := by
      symm
      apply sum_subset
      · intro d hd
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hd).2)
      · intro d hd hdn
        have h₀ : d < 2 := by
          have hle := Nat.le_of_lt_succ (mem_range.mp hd)
          have hlt : ¬ 2 ≤ d := fun h => hdn (mem_Icc.mpr ⟨h, hle⟩)
          omega
        have he : Icc 1 (d / 2) = ∅ := Icc_eq_empty_of_lt (by omega)
        simp [he]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_mixed_odd_three_central_square_core_le_profile_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_mixed_odd_three_central_square_core_le_profile_sum
