module

public import Erdos1160.FiniteRangeTransferSieve
import all Erdos1160.FiniteRangeTransferSieve
import all Erdos1160.Order3584RankEightDihedral
import Erdos1160.OddPartThreeSplitCount
import Erdos1160.Order1024RankNineCentralCount
import Erdos1160.PrimeThreeModFourDihedral

/-! # Groups of order 45056 -/

public section

open GroupExtension Subgroup

namespace Erdos1160

local instance order45056PrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

private theorem eleven_sylow_card_le_of_rank {N : Type*} [Group N] [Finite N] (hN : IsPGroup 2 N)
    (R : Sylow 11 (MulAut N)) (hr : Group.rank N ≤ 12) : Nat.card R ≤ 11 := by
  have h := Nat.le_of_dvd (pow_pos (by decide : 0 < 11) _)
    (card_sylow_mulAut_dvd_gl_prime_part (by decide : 11 ≠ 2) hN R)
  rw [Higman.factorization_glCard_odd_period (p := 11) (e := 10) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)] at h
  have hzero : ∀ i : Fin 2, i.val.factorial.factorization 11 = 0 := by decide +kernel
  rw [hzero ⟨Group.rank N / 10, by omega⟩, add_zero] at h
  exact h.trans (Nat.pow_le_pow_right (by decide) (show Group.rank N / 10 ≤ 1 by omega))

private theorem order45056_normal_two_le : gWith HasNormalSylowTwo 45056 ≤ 2 * g 4096 := by
  apply normal_sylow_two_prime_classes_le_of_representatives 11 12 2 (by decide)
  intro P hP
  let R : Sylow 11 (MulAut P) := default
  have hR := eleven_sylow_card_le_of_rank (IsPGroup.of_card hP) R (rank_le_of_card_two_pow P hP)
  let : Finite (MulAut P) :=
    Finite.of_injective (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
  let : Finite (Subgroup R.toSubgroup) :=
    Finite.of_injective (fun H : Subgroup R.toSubgroup => (H : Set R.toSubgroup))
      SetLike.coe_injective
  let C := Multiplicative (ZMod 11)
  have hC : Nat.card C = 11 := by simp [C]
  obtain ⟨ψ, hψ⟩ := exists_prime_action_representatives_in_sylow hC R
  let A := Option {H : Subgroup R.toSubgroup // Nat.card H = 11}
  refine ⟨A, inferInstance, ψ, ?_, hψ⟩
  have hcount := (prime_subgroups_card_bound (G := R.toSubgroup) (p := 11)).trans hR
  rw [show Nat.card A = Nat.card {H : Subgroup R.toSubgroup // Nat.card H = 11} + 1 by
    exact Finite.card_option]
  omega

private theorem order45056_dihedral_le :
    gWith (ExtensionOfKernelOrder 2048 (DihedralGroup 11)) 45056 ≤ g 2048 * 2 ^ 76 := by
  apply gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E (DihedralGroup 11))) 2048 45056
  · rintro _ _ _ e ⟨S⟩
    exact ⟨changeKernel e S⟩
  · intro N hN
    let R : Sylow 11 (MulAut N) := default
    have hr := rank_le_of_card_two_pow N (a := 11) hN
    have hR := eleven_sylow_card_le_of_rank (IsPGroup.of_card (n := 11) hN) R (hr.trans (by decide))
    have h := gWith_dihedralPrime_fixed_kernel_le_frattini_involutions N (p := 11)
      (a := 11) (by decide) hN R
    rw [hN] at h
    have hb : ∀ r : Fin 12, 11 * (binaryInvolutionSum r.val * 2 ^ (r.val * (11 - r.val))) * 2048 ≤ 2 ^ 76 := by
      decide +kernel
    exact (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hR))).trans
      (hb ⟨Group.rank N, by omega⟩)

/-- The normal Sylow-two groups and dihedral extensions fit below the exponent-sixteen row cap. -/
theorem order45056_count_le : g 45056 ≤ 2 ^ 167 := by
  let P := ExtensionOfKernelOrder 2048 (DihedralGroup 11)
  let F : Fin 2 → FiniteGrp.{0} → Prop := ![HasNormalSylowTwo, P]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 45056) (P := fun _ => True) (by
    intro G hG _
    by_cases h2 : HasNormalSylowTwo G
    · exact ⟨0, h2⟩
    · exact ⟨1, extensionOfKernelOrder_dihedral_of_prime_three_mod_four_of_nonnormal_two
        (p := 11) (a := 12) G hG (by decide) h2⟩)
  have hsum : g 45056 ≤ gWith HasNormalSylowTwo 45056 + gWith P 45056 := by
    simpa only [F, g, gWith, and_true, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Matrix.cons_val_zero, Matrix.cons_val_succ] using h
  have h12 := FiniteRange.preceding_le (q := 4096) (by decide) (by decide)
  change g 4096 ≤ 990735993348860970138558416725999616 at h12
  exact (hsum.trans (Nat.add_le_add (order45056_normal_two_le.trans (Nat.mul_le_mul_left 2 h12))
    (order45056_dihedral_le.trans (Nat.mul_le_mul_right _ order2048_classes_le_of_order6144)))).trans
    (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.order45056_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order45056_count_le
