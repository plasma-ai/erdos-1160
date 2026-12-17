module

public import Erdos1160.Order3584DihedralLowRanks
public import Erdos1160.Order1024ClassBound
public import Erdos1160.Order1024RankNineCentralCount
import all Erdos1160.Order6144DihedralLangCount
import Erdos1160.Order3584NormalSylow
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.Order3584RankEightDihedral
import all Erdos1160.Order3072DihedralLangCount

/-!
# Counting groups of order 14336

In the mixed Sylow case the binary kernel has order 1024 and rank six through ten.
Three rotation orbits determine the reflection at ranks six and seven.
At higher ranks the Frattini involutions bound the reflection choices.
-/

public section

open CategoryTheory Finset GroupExtension

namespace Erdos1160

local instance order14336PrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private theorem seven_sylow_card_le_of_rank_le_eleven {N : Type*} [Group N] [Finite N] (hN : IsPGroup 2 N)
    (T : Sylow 7 (MulAut N)) (hr : Group.rank N ≤ 11) :
    Nat.card T ≤ 7 ^ (Group.rank N / 3) := by
  have h := Nat.le_of_dvd (pow_pos Nat.prime_seven.pos _)
    (card_sylow_mulAut_dvd_gl_prime_part (by decide : 7 ≠ 2) hN T)
  rw [Higman.factorization_glCard_odd_period (p := 7) (e := 3) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)] at h
  have hzero : ∀ i : Fin 4, i.val.factorial.factorization 7 = 0 := by decide +kernel
  rwa [hzero ⟨Group.rank N / 3, by omega⟩, add_zero] at h

private theorem normal_sylow_two_14336_le : gWith HasNormalSylowTwo 14336 ≤ 58 * g 2048 := by
  apply normal_sylow_two_prime_classes_le_of_representatives 7 11 58 (by decide)
  intro P hP
  let S : Sylow 7 (MulAut P) := default
  have hr := rank_le_of_card_two_pow P (a := 11) hP
  have hs : Nat.card S ≤ 343 := (seven_sylow_card_le_of_rank_le_eleven (IsPGroup.of_card hP) S hr).trans
    (Nat.pow_le_pow_right Nat.prime_seven.pos (show Group.rank P / 3 ≤ 3 by omega))
  let : Finite (MulAut P) := Finite.of_injective
    (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
  let : Finite (Subgroup S.toSubgroup) := Finite.of_injective
    (fun H : Subgroup S.toSubgroup => (H : Set S.toSubgroup)) SetLike.coe_injective
  let C := Multiplicative (ZMod 7)
  have hC : Nat.card C = 7 := by simp [C]
  obtain ⟨ψ, hψ⟩ := exists_prime_action_representatives_in_sylow hC S
  let A := Option {H : Subgroup S.toSubgroup // Nat.card H = 7}
  refine ⟨A, inferInstance, ψ, ?_, hψ⟩
  have hcount := (prime_subgroups_card_bound (G := S.toSubgroup) (p := 7)).trans hs
  rw [show Nat.card A = Nat.card {H : Subgroup S.toSubgroup // Nat.card H = 7} + 1 by
    exact Finite.card_option]
  norm_num at hcount ⊢
  omega

/-- Both nonnormal Sylow subgroups give a dihedral quotient with an order-1024 kernel
of generator rank at least six. -/
theorem order14336_mixed_dihedral_extension (E : FiniteGrp.{0}) (hE : Nat.card E = 14336)
    (h2 : ¬ HasNormalSylowTwo E) (h7 : ¬ HasNormalPrime 7 E) :
    ∃ N : FiniteGrp.{0}, Nat.card N = 1024 ∧ 6 ≤ Group.rank N ∧
      Nonempty (GroupExtension N E (DihedralGroup 7)) := by
  obtain ⟨N, hN, ⟨S⟩⟩ := extensionOfKernelOrder_dihedral_of_prime_three_mod_four_of_nonnormal_two
    (p := 7) (a := 11) E hE (by decide) h2
  obtain ⟨r, s, hr, hs, hp, hc⟩ := prime_dihedral_lifts (p := 7) (a := 11) (by decide)
    S.rightHom S.rightHom_surjective hE
  let d : S.DihedralPrimeLifts := ⟨r, s, hr, hs, hp, hc⟩
  exact ⟨N, hN, seven_dihedral_kernel_rank_ge_six S d
    (order1792_rotation_action_ne_one S d h7) (IsPGroup.of_card (n := 10) hN), ⟨S⟩⟩

private def order14336DihedralWeight (r : ℕ) : ℕ :=
  7 ^ (r / 3) * (if r ≤ 7 then 1024 ^ 3 else binaryInvolutionSum r * 2 ^ (r * (10 - r))) * 1024

private theorem order14336_fixed_kernel_le (N : FiniteGrp.{0}) (hN : Nat.card N = 1024) :
    gWith (fun E => ¬ HasNormalPrime 7 E ∧ Nonempty (GroupExtension N E (DihedralGroup 7))) 14336 ≤
      order14336DihedralWeight (Group.rank N) := by
  let T : Sylow 7 (MulAut N) := default
  have hp : IsPGroup 2 N := IsPGroup.of_card (n := 10) hN
  have hr := rank_le_of_card_two_pow N (a := 10) hN
  have hT := seven_sylow_card_le_of_rank_le_eleven hp T (by omega)
  unfold order14336DihedralWeight
  split_ifs with hlo
  · exact gWith_seven_dihedral_kernel_le_of_rank_le_seven N (a := 10) hN hlo T hT
  · have h := gWith_dihedralPrime_fixed_kernel_le_frattini_involutions N (p := 7)
      (a := 10) (by decide) hN T
    rw [hN] at h
    exact (Higman.gWith_le_of_order_cover (fun _ _ hp => hp.2)).trans
      (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hT)))

/-- Count the mixed Sylow family over the five possible kernel ranks. -/
theorem gWith_order14336_mixed_le :
    gWith (fun E => ¬ HasNormalSylowTwo E ∧ ¬ HasNormalPrime 7 E) 14336 ≤ 24534629186273865334751597055442944 := by
  let P (N E : FiniteGrp.{0}) := ¬ HasNormalPrime 7 E ∧ Nonempty (GroupExtension N E (DihedralGroup 7))
  let Q (i : Fin 5) (E : FiniteGrp.{0}) :=
    ∃ N : FiniteGrp.{0}, Nat.card N = 1024 ∧ Group.rank N = 6 + i.val ∧ P N E
  let caps : Fin 5 → ℕ := ![13133066850566543, 9035305195293553, 1127004541208977, 8439200, 1]
  have hK (i : Fin 5) : gWith (fun N => Group.rank N = 6 + i.val) 1024 ≤ caps i := by
    fin_cases i
    · exact order1024_rank_6_dihedral_kernel_classes_le
    · exact order1024_rank_seven_classes_le
    · exact order1024_rank_8_dihedral_kernel_classes_le
    · exact order1024_rank_nine_central_classes_le
    · exact (rank_two_group_classes_le 10 0).trans_eq (by decide +kernel)
  have hQ (i : Fin 5) : gWith (Q i) 14336 ≤
      caps i * order14336DihedralWeight (6 + i.val) := by
    refine (gWith_by_restricted_kernel_le (fun N => Group.rank N = 6 + i.val) P 1024 14336
      (order14336DihedralWeight (6 + i.val)) ?_ ?_).trans (Nat.mul_le_mul_right _ (hK i))
    · rintro _ _ _ e ⟨h7, ⟨S⟩⟩
      exact ⟨h7, ⟨changeKernel e S⟩⟩
    · intro N hN hr
      rw [← hr]
      exact order14336_fixed_kernel_le N hN
  calc
    _ ≤ ∑ i, gWith (Q i) 14336 := by
      apply Higman.gWith_le_sum_of_order_cover Q
      rintro E hE ⟨h2, h7⟩
      obtain ⟨N, hN, hlo, hS⟩ := order14336_mixed_dihedral_extension E hE h2 h7
      have hup := rank_le_of_card_two_pow N (a := 10) hN
      exact ⟨⟨Group.rank N - 6, by omega⟩, N, hN, by dsimp; omega, h7, hS⟩
    _ ≤ ∑ i, caps i * order14336DihedralWeight (6 + i.val) := sum_le_sum fun i _ => hQ i
    _ = _ := by decide +kernel

/-- Count all order-14336 groups by their normal Sylow and mixed families. -/
theorem order14336_count_le : g 14336 ≤ 24539118532651510916805587741073408 := by
  let F : Fin 3 → FiniteGrp.{0} → Prop :=
    ![HasNormalPrime 7, HasNormalSylowTwo, fun E => ¬ HasNormalSylowTwo E ∧ ¬ HasNormalPrime 7 E]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 14336) (P := fun _ => True) (by
    intro E _ _
    by_cases h7 : HasNormalPrime 7 E
    · exact ⟨0, h7⟩
    by_cases h2 : HasNormalSylowTwo E
    · exact ⟨1, h2⟩
    · exact ⟨2, h2, h7⟩)
  have hsum : g 14336 ≤ gWith (HasNormalPrime 7) 14336 +
      (gWith HasNormalSylowTwo 14336 + gWith (fun E => ¬ HasNormalSylowTwo E ∧ ¬ HasNormalPrime 7 E) 14336) := by
    simpa only [F, g, gWith, and_true, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one] using h
  exact hsum.trans ((Nat.add_le_add (normal_prime_classes_le 7 2048 (by decide))
    (Nat.add_le_add normal_sylow_two_14336_le gWith_order14336_mixed_le)).trans
    ((Nat.add_le_add (Nat.mul_le_mul_left 2048 order2048_classes_le_of_order6144)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 58 order2048_classes_le_of_order6144) _)).trans
      (by decide)))

/-- The order-14336 solvable row in the exponent-fourteen subtotal. -/
theorem order14336_solvable_count_le :
    gWith (fun G => Group.IsSolvable G) 14336 ≤ 24539118532651510916805587741073408 :=
  (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite 14336)).trans
    order14336_count_le

end Erdos1160

/-- info: 'Erdos1160.order14336_solvable_count_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order14336_solvable_count_le
