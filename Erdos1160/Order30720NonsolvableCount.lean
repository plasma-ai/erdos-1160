module

public import Erdos1160.FifteenExtensionReduction
public import Erdos1160.Order30720Count
import Erdos1160.BinaryInvolutionSum
import Erdos1160.FivePointGenerators
import Erdos1160.DihedralBinaryKernelCount
import all Erdos1160.Order1920Nonsolvable
import all Erdos1160.Order30720MixedCoreCount
import all Erdos1160.Order768NormalSylowBudget
import Erdos1160.BinaryFrattiniOddActions
import Erdos1160.BinaryGLPrimePart
import Erdos1160.RestrictedKernelCount

/-! # Nonsolvable groups of order 30720 -/

@[expose] public section

open Equiv Finset
namespace Erdos1160

private def fivePointWeight (n b r : ℕ) : ℕ :=
  binaryInvolutionSum r * 2 ^ (r * (n-r)) * 5 ^ (r / 4) * (2 ^ n) ^ (b+1).choose 2

private theorem five_point_classes_by_rank (Q : Type) [Group Q] [Finite Q] {n b : ℕ}
    (hn : n ≤ 19) (hQ : Nat.card Q = 2 ^ b * 15)
    (hgen : ∃ q : Fin 2 → Q, Subgroup.closure (Set.range q) = ⊤ ∧ orderOf (q 0) = 2 ∧ q 1 ^ 5 = 1)
    (cap : Fin (n+1) → ℕ) (hc : ∀ r : Fin (n+1), gWith (fun N => Group.rank N = r.val) (2^n) ≤ cap r) :
    gWith (ExtensionOfKernelOrder (2^n) Q) (2^n * (2^b*15)) ≤
      ∑ r : Fin (n+1), cap r * fivePointWeight n b r.val := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P (N E : FiniteGrp.{0}) := Nonempty (GroupExtension N E Q)
  let F (r : Fin (n+1)) (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0},
    Nat.card N = 2^n ∧ Group.rank N = r.val ∧ P N E
  have hs := Higman.gWith_le_sum_of_order_cover (P := ExtensionOfKernelOrder (2^n) Q)
    (n := 2^n * (2^b*15)) F (by
      rintro E _ ⟨N,hN,h⟩
      have hr := rank_le_of_card_two_pow N hN
      exact ⟨⟨Group.rank N,by omega⟩,N,hN,rfl,h⟩)
  apply hs.trans
  apply sum_le_sum
  intro r _
  apply le_trans _ (Nat.mul_le_mul_right _ (hc r))
  apply gWith_by_restricted_kernel_le (fun N => Group.rank N = r.val) P
  · exact fun _ _ _ e ⟨S⟩ => ⟨changeKernel e S⟩
  · intro N hN hr
    have hp : IsPGroup 2 N := IsPGroup.of_card hN
    have hA := card_mulAut_frattini_involutive_le_involutionSum N hp hN
    rw [hr] at hA
    have hB (R : Sylow 5 (MulAut N)) : Nat.card R ≤ 5 ^ (r.val/4) := by
      have h := card_sylow_mulAut_dvd_gl_prime_part (by decide : (5 : ℕ) ≠ 2) hp R
      rw [hr] at h
      have ht : ∀ d : Fin 20, (Higman.glCard d.val).factorization 5 = d.val/4 := by
        intro d
        rw [Higman.factorization_glCard_odd_period (p := 5) (e := 4) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide +kernel)]
        have hsmall : ∀ i : Fin 5, i.val.factorial.factorization 5 = 0 := by decide +kernel
        rw [hsmall ⟨d.val/4,by omega⟩,add_zero]
      exact (Nat.le_of_dvd (by positivity) h).trans_eq
        (congrArg (fun k : ℕ => 5 ^ k) (ht ⟨r.val,by omega⟩))
    exact gWith_order1920_five_point_fixed_kernel_le N Q hN hQ hgen hA hB

theorem gWith_order30720_nonsolvable_le :
    gWith (fun G => ¬ Group.IsSolvable G) 30720 ≤ 618268933283343887206104967413760 := by
  have hA : Nat.card (alternatingGroup (Fin 5)) = 2^2*15 := by
    rw [nat_card_alternatingGroup,Nat.card_fin]
    decide
  have hS : Nat.card (Perm (Fin 5)) = 2^3*15 := by rw [Nat.card_perm,Nat.card_fin]; decide
  have ha := five_point_classes_by_rank _ (n := 9) (by decide) hA
    exists_generators_alternating_five_with_order_two_and_fifth_power kernelCap512 rank_classes_512
  have hs := five_point_classes_by_rank _ (n := 8) (by decide) hS
    exists_generators_symmetric_five_with_order_two_and_fifth_power order256RankCap order256_rank_le_cap
  exact (gWith_nonsolvable_two_pow_mul_fifteen_le_extension_counts 11).trans
    ((Nat.add_le_add ha hs).trans_eq (by decide +kernel))

theorem g_order30720_le : g 30720 ≤ 61196658134113321575324217080283580596224 := by
  rw [g_eq_solvable_add_nonsolvable]
  exact Nat.add_le_add gWith_order30720_solvable_le gWith_order30720_nonsolvable_le

end Erdos1160

/-- info: 'Erdos1160.gWith_order30720_nonsolvable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order30720_nonsolvable_le
