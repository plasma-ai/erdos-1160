module

public import Erdos1160.Definitions
import Erdos1160.BinaryOddSylowAut
import Erdos1160.Order1024ClassBound
import all Erdos1160.Order3584Count
import all Erdos1160.Order3584RankEightDihedral
import Erdos1160.PrimeThreeModFourDihedral

/-! # Group classes at order 31744 in the exponent-fifteen budget -/

@[expose] public section

namespace Erdos1160

local instance order31744PrimeThirtyOne : Fact (Nat.Prime 31) := ⟨by decide⟩

private theorem normal_sylow_two_31744_le : gWith HasNormalSylowTwo 31744 ≤ (4 ^ 10) * g 1024 := by
  apply normal_sylow_two_prime_classes_le_of_representatives 31 10 (4 ^ 10) (by decide)
  intro P hP
  let S : Sylow 31 (MulAut P) := default
  have hs := card_sylow_odd_prime_mulAut_le_four_pow (by decide : 31 ≠ 2) hP S
  let : Finite (MulAut P) :=
    Finite.of_injective (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective
  let : Finite (Subgroup S.toSubgroup) :=
    Finite.of_injective (fun H : Subgroup S.toSubgroup => (H : Set S.toSubgroup)) SetLike.coe_injective
  let C := Multiplicative (ZMod 31)
  have hC : Nat.card C = 31 := by simp [C]
  obtain ⟨ψ, hψ⟩ := exists_prime_action_representatives_in_sylow hC S
  let A := Option {H : Subgroup S.toSubgroup // Nat.card H = 31}
  refine ⟨A, inferInstance, ψ, ?_, hψ⟩
  have hcount := (prime_subgroups_card_bound (G := S.toSubgroup) (p := 31)).trans hs
  rw [show Nat.card A = Nat.card {H : Subgroup S.toSubgroup // Nat.card H = 31} + 1 by
    exact Finite.card_option]
  norm_num at hcount ⊢
  omega

private theorem order31744_dihedral_le :
    gWith (ExtensionOfKernelOrder 512 (DihedralGroup 31)) 31744 ≤ g 512 * 2 ^ 76 := by
  apply gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E (DihedralGroup 31)))
  · rintro _ _ _ e ⟨S⟩
    exact ⟨changeKernel e S⟩
  · intro N hN
    let R : Sylow 31 (MulAut N) := default
    have h := gWith_dihedralPrime_fixed_kernel_le_frattini_involutions N
      (p := 31) (a := 9) (by decide) hN R
    have hr := rank_le_of_card_two_pow N (a := 9) hN
    have hR : Nat.card R ≤ 4 ^ 9 := card_sylow_odd_prime_mulAut_le_four_pow (by decide) hN R
    have hw : ∀ i : Fin 10,
        (4 ^ 9) * (binaryInvolutionSum i.val * 2 ^ (i.val * (9 - i.val))) * 512 ≤ 2 ^ 76 := by
      decide +kernel
    rw [hN] at h
    exact h.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hR)).trans
      (hw ⟨Group.rank N, by omega⟩))

/-- The normal Sylow-two and dihedral quotient families both fit the reserved allowance. -/
theorem order31744_count_le_two_pow_138 : g 31744 ≤ 2 ^ 138 := by
  let A := classesWith HasNormalSylowTwo 31744
  let B := classesWith (ExtensionOfKernelOrder 512 (DihedralGroup 31)) 31744
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 31744} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases hTwo : HasNormalSylowTwo G
    · exact Or.inl ⟨G, ⟨hG, hTwo⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, extensionOfKernelOrder_dihedral_of_prime_three_mod_four_of_nonnormal_two
        (p := 31) (a := 10) G hG (by decide) hTwo⟩, rfl⟩
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le A B
    _ ≤ 4 ^ 10 * g 1024 + g 512 * 2 ^ 76 := Nat.add_le_add normal_sylow_two_31744_le order31744_dihedral_le
    _ ≤ 4 ^ 10 * 2 ^ 60 + 2 ^ 48 * 2 ^ 76 := Nat.add_le_add
      (Nat.mul_le_mul_left _ order1024_classes_le_two_pow60) (Nat.mul_le_mul_right _ order512_le_two_pow48)
    _ ≤ _ := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.order31744_count_le_two_pow_138' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order31744_count_le_two_pow_138
