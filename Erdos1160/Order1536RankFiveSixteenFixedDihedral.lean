module

public import Erdos1160.Order256RankFivePointwiseFrattiniCount
public import Erdos1160.DihedralExactFixedRotationCount
import Erdos1160.ClassTwoKernelRankCount
import Erdos1160.FrattiniImageSylowThree
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.Order256RankFiveFrattiniFixedSplit
import Erdos1160.Order256RankFiveNoncentralElementaryFrattini
import Erdos1160.Order256RankFivePointwiseSixteenFixedInverters
import Erdos1160.Order256RankFiveSixteenFixedInverters
import Erdos1160.RestrictedKernelCount

/-!
# Order-1536 dihedral quotients with sixteen fixed elements at rank five

The two rotation profiles have separate kernel class counts and reflection
bounds. Their sum counts all rank-five kernels of order 256.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

private theorem rank_five_sixteen_fixed_profile_kernel_le (N : FiniteGrp.{0})
    (hN : Nat.card N = 256) (hr : Group.rank N = 5) (c B : ℕ)
    (hB : ∀ a : MulAut N, orderOf a = 3 → SixteenFixedFrattiniRotation c a →
      Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧ b * a = a⁻¹ * b} ≤ B) :
    gWith (HasDihedralRotationCondition N (SixteenFixedFrattiniRotation c)) 1536 ≤ 4 * (B * 16) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
  have hp := IsPGroup.of_card (p := 2) (n := 8) hN
  have hdiv := card_sylow_three_frattini_image_dvd_three_pow_frattini hp P
  have hcard := Nat.le_of_dvd (by positivity) hdiv
  have h9 : (3 : ℕ) ^ (5 / 2 + (5 / 2).factorial.factorization 3) = 9 := by decide +kernel
  rw [hr, h9] at hcard
  have hP : (Nat.card P - 1) / 2 ≤ 4 := by omega
  have hone : ¬ SixteenFixedFrattiniRotation c (1 : MulAut N) := by
    intro h
    have h' := h.1
    simp [hN] at h'
  have hc (e a : MulAut N) :
      SixteenFixedFrattiniRotation c (MulAut.conj e a) ↔ SixteenFixedFrattiniRotation c a := by
    have he : MulAut.conj e a = MulAut.congr e a := by
      ext x
      simp [MulAut.conj_apply, MulAut.congr_apply]
    rw [he, sixteenFixedFrattiniRotation_congr]
  have h := gWith_dihedral_rotation_condition_le_of_fiber_bound N (n := 8) hN P hP
    (SixteenFixedFrattiniRotation c) hone hc (fun a => sixteenFixedFrattiniRotation_inv a c)
    (fun a ha hA => (gWith_dihedral_fixed_rotation_frattini_le N hp a).trans
      (Nat.mul_le_mul (hB a ha hA) hA.1.le))
  simpa only [hN] using h

private theorem order256_rank_five_two_fixed_kernel_le :
    gWith (RankFiveSixteenFixedKernel 2) 256 ≤ 14889081 := by
  let R (b : Bool) (N : FiniteGrp.{0}) :=
    if b then RankFiveNoncentralElementaryFrattini N
    else Higman.HasCentralElementarySquares N ∧ Group.rank N = 5
  have h := Higman.gWith_le_sum_of_order_cover R (P := RankFiveSixteenFixedKernel 2) (n := 256) (by
    rintro N hN ⟨hr, a, ha, _, hΦfixed⟩
    have hpow : a ^ 3 = 1 := orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq ha)
    obtain ⟨e⟩ := order256_rank_five_frattini_elementary_of_two_fixed hN hr a hpow hΦfixed
    by_cases hc : frattini N ≤ center N
    · refine ⟨false, ⟨?_, hr⟩⟩
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hp := IsPGroup.of_card (p := 2) (n := 8) hN
      have hS : closure (Set.range fun x : N => x ^ 2) ≤ frattini N := by
        rw [← exponentTwoLayer_top_eq_frattini hp, closure_le]
        rintro _ ⟨x, rfl⟩
        exact square_mem_exponentTwoLayer (mem_top x)
      refine ⟨hS.trans hc, ?_⟩
      intro x
      let y : frattini N := ⟨x.val, hS x.property⟩
      have hy : (e y) ^ 2 = 1 := by
        apply Multiplicative.toAdd.injective
        funext i
        change ((2 : ℕ) • (e y).toAdd) i = 0
        rw [two_nsmul]
        exact CharTwo.add_self_eq_zero _
      have hy' : y ^ 2 = 1 := e.injective (by rw [map_pow, map_one, hy])
      exact Subtype.ext (congrArg (fun z : frattini N => (z : N)) hy')
    · exact ⟨true, hr, ⟨e⟩, hc⟩)
  have hR (b : Bool) : gWith (R b) 256 ≤ if b then 2 ^ 19 else 14364793 := by
    cases b
    · exact (Higman.central_elementary_square_count_rank_le 5 3).trans (by decide +kernel)
    · exact order256_rank_five_noncentral_elementary_frattini_le
  calc
    _ ≤ ∑ b, gWith (R b) 256 := h
    _ ≤ ∑ b : Bool, if b then 2 ^ 19 else 14364793 := Finset.sum_le_sum fun b _ => hR b
    _ ≤ 14889081 := by decide +kernel

private theorem rank_five_sixteen_fixed_pointwise_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ RankFiveSixteenFixedKernel 8 N ∧
      HasDihedralRotationCondition N (SixteenFixedFrattiniRotation 8) E) 1536 ≤ 1288490188800 := by
  have h := gWith_by_restricted_kernel_le (RankFiveSixteenFixedKernel 8)
    (fun N => HasDihedralRotationCondition N (SixteenFixedFrattiniRotation 8)) 256 1536 15360
    (fun N N' E e h => sixteenFixedFrattiniRotation_changeKernel N N' E e 8 h) (by
      intro N hN hr
      apply rank_five_sixteen_fixed_profile_kernel_le N hN hr.1 8 240
      intro a ha hF
      have hΦ := card_frattini_order256_rank_five hN hr.1
      have hpoint := pointwise_frattini_of_fixedCard_eq a (hF.2.trans hΦ.symm)
      exact card_order256_rank_five_sixteen_fixed_inverters_of_pointwise_frattini_le
        hN hr.1 a ha hF.1 hpoint)
  exact h.trans (Nat.mul_le_mul_right _ order256_rank_five_pointwise_sixteen_fixed_kernel_le)

private theorem rank_five_sixteen_fixed_two_fixed_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ RankFiveSixteenFixedKernel 2 N ∧
      HasDihedralRotationCondition N (SixteenFixedFrattiniRotation 2) E) 1536 ≤ 4025054601216 := by
  have h := gWith_by_restricted_kernel_le (RankFiveSixteenFixedKernel 2)
    (fun N => HasDihedralRotationCondition N (SixteenFixedFrattiniRotation 2)) 256 1536 270336
    (fun N N' E e h => sixteenFixedFrattiniRotation_changeKernel N N' E e 2 h) (by
      intro N hN hr
      apply rank_five_sixteen_fixed_profile_kernel_le N hN hr.1 2 4224
      intro a ha hF
      exact card_order256_rank_five_sixteen_fixed_inverters_of_two_frattini_fixed_le
        hN hr.1 a ha hF.1 hF.2)
  exact h.trans (Nat.mul_le_mul_right _ order256_rank_five_two_fixed_kernel_le)

/-- The rank-five sixteen-fixed dihedral branch has at most 5313544790016 classes. -/
theorem gWith_order1536_dihedral_rank_five_sixteen_fixed_le :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ Group.rank N = 5 ∧
      HasExactFixedDihedralRotation N 16 E) 1536 ≤ 5313544790016 := by
  let Q (b : Bool) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 256 ∧ RankFiveSixteenFixedKernel (if b then 8 else 2) N ∧
      HasDihedralRotationCondition N (SixteenFixedFrattiniRotation (if b then 8 else 2)) E
  have hQ (b : Bool) : gWith (Q b) 1536 ≤ if b then 1288490188800 else 4025054601216 := by
    cases b
    · exact rank_five_sixteen_fixed_two_fixed_le
    · exact rank_five_sixteen_fixed_pointwise_le
  calc
    _ ≤ ∑ b, gWith (Q b) 1536 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      rintro E _ ⟨N, hN, hr, S, d, hF⟩
      let a := S.conjAct d.rotation
      have ha : orderOf a = 3 := orderOf_eq_prime (by
        change S.conjAct d.rotation ^ 3 = 1
        rw [← map_pow, d.rotation_cube, map_one]) (by
          intro hn
          change Nat.card {x : N // a x = x} = 16 at hF
          simp [hn, hN] at hF)
      let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hp := IsPGroup.of_card (p := 2) (n := 8) hN
      obtain ⟨e₀⟩ := frattini_binary_coordinates hp
      let e : N ⧸ frattini N ≃* Multiplicative (Fin 5 → ZMod 2) := by
        rw [← hr]
        exact e₀
      rcases rank_five_sixteen_fixed_frattini_profiles hN a ha hF e with hΦ | hΦ
      · exact ⟨true, N, hN, ⟨hr, a, ha, hF, hΦ.1⟩, S, d, hF, hΦ.1⟩
      · exact ⟨false, N, hN, ⟨hr, a, ha, hF, hΦ.1⟩, S, d, hF, hΦ.1⟩
    _ ≤ ∑ b : Bool, if b then 1288490188800 else 4025054601216 :=
      Finset.sum_le_sum fun b _ => hQ b
    _ ≤ 5313544790016 := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.gWith_order1536_dihedral_rank_five_sixteen_fixed_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1536_dihedral_rank_five_sixteen_fixed_le
