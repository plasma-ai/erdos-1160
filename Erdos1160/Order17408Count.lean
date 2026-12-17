module

public import Erdos1160.SolvablePrimeCoreSplit
public import Erdos1160.PrimeAffineExtensionCount
public import Erdos1160.PrimeOddPartAffine
public import Erdos1160.Order1024ClassBound
import Erdos1160.CyclicQuotientNormalSylowTwo
import Erdos1160.TwicePrimeModels
import Erdos1160.Order3584NormalSylow
import all Erdos1160.Order3584RankEightDihedral
import all Erdos1160.Order2560Count
import Erdos1160.Order256RankBudget
import Erdos1160.OrderThreeHundredEightyFourRankFiveSharp
import Erdos1160.OrderSixtyFourRankTwoDeduplicated
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

open CategoryTheory Finset GroupExtension

namespace Erdos1160

local instance order17408PrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance order17408PrimeSeventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Seventeen first divides a binary general linear group in dimension eight. -/
private theorem seventeen_sylow_card_le {N : Type*} [Group N] [Finite N] (hN : IsPGroup 2 N)
    (T : Sylow 17 (MulAut N)) (hr : Group.rank N ≤ 10) :
    Nat.card T ≤ 17 ^ (Group.rank N / 8) := by
  have h := Nat.le_of_dvd (pow_pos (by decide : 0 < 17) _)
    (card_sylow_mulAut_dvd_gl_prime_part (by decide : 17 ≠ 2) hN T)
  rw [Higman.factorization_glCard_odd_period (p := 17) (e := 8) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)] at h
  have hzero : ∀ i : Fin 2, i.val.factorial.factorization 17 = 0 := by decide +kernel
  rwa [hzero ⟨Group.rank N / 8, by omega⟩, add_zero] at h

private theorem normal_sylow_two_17408_le : gWith HasNormalSylowTwo 17408 ≤ 2 * g 1024 := by
  apply normal_sylow_two_prime_classes_le_of_representatives 17 10 2 (by decide)
  intro P hP
  let S : Sylow 17 (MulAut P) := default
  have hs := seventeen_sylow_card_le (IsPGroup.of_card hP) S (rank_le_of_card_two_pow P hP)
  have hsize : Nat.card S ≤ 17 := hs.trans <| by
    have hr := rank_le_of_card_two_pow P (a := 10) hP
    exact (Nat.pow_le_pow_right (by decide : 0 < 17) (show Group.rank P / 8 ≤ 1 by omega))
  let : Finite (MulAut P) :=
    Finite.of_injective (fun f : MulAut P => (f : P → P)) DFunLike.coe_injective
  let : Finite (Subgroup S.toSubgroup) :=
    Finite.of_injective (fun H : Subgroup S.toSubgroup => (H : Set S.toSubgroup))
      SetLike.coe_injective
  let C := Multiplicative (ZMod 17)
  have hC : Nat.card C = 17 := by simp [C]
  obtain ⟨ψ, hψ⟩ := exists_prime_action_representatives_in_sylow hC S
  let A := Option {H : Subgroup S.toSubgroup // Nat.card H = 17}
  refine ⟨A, inferInstance, ψ, ?_, hψ⟩
  have hcount := (prime_subgroups_card_bound (G := S.toSubgroup) (p := 17)).trans hsize
  rw [show Nat.card A = Nat.card {H : Subgroup S.toSubgroup // Nat.card H = 17} + 1 by
    exact Finite.card_option]
  omega


/-- The index-34 core quotient gives a dihedral extension over a kernel of order 512. -/
private theorem order17408_dihedral_le :
    gWith (ExtensionOfKernelOrder 512 (DihedralGroup 17)) 17408 ≤ 5521810218435106266511052898304 := by
  let P (N E : FiniteGrp.{0}) := Nonempty (GroupExtension N E (DihedralGroup 17))
  have hcount : gWith (ExtensionOfKernelOrder 512 (DihedralGroup 17)) 17408 ≤ g 512 * 19617410694774784 := by
    apply gWith_by_kernel_le P
    · rintro _ _ _ e ⟨S⟩
      exact ⟨changeKernel e S⟩
    · intro N hN
      let R : Sylow 17 (MulAut N) := default
      have hr := rank_le_of_card_two_pow N (a := 9) hN
      have hS := seventeen_sylow_card_le (IsPGroup.of_card (n := 9) hN) R (by omega)
      have hR : Nat.card R ≤ 17 :=
        hS.trans (Nat.pow_le_pow_right (by decide : 0 < 17) (show Group.rank N / 8 ≤ 1 by omega))
      have hc := gWith_dihedralPrime_fixed_kernel_le_frattini_involutions N (p := 17)
        (a := 9) (by decide) hN R
      have hnum : ∀ d : Fin 10,
          17 * (binaryInvolutionSum d.val * 2 ^ (d.val * (9 - d.val))) * 512 ≤ 19617410694774784 := by
        decide +kernel
      rw [hN] at hc
      exact hc.trans <| (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hR)).trans
        (hnum ⟨Group.rank N, by omega⟩)
  exact hcount.trans ((Nat.mul_le_mul_right _ order512_le_two_pow48).trans_eq (by decide))

private noncomputable def seventeenAction (b : ℕ) : CyclicPrime (2 ^ b) →* MulAut (CyclicPrime 17) := by
  classical
  exact if h : ∃ φ : CyclicPrime (2 ^ b) →* MulAut (CyclicPrime 17), Function.Injective φ then h.choose else 1

private abbrev SeventeenQuotient (b : ℕ) := CyclicPrime 17 ⋊[seventeenAction b] CyclicPrime (2 ^ b)

private abbrev AffineCore (b : ℕ) := ExtensionOfKernelOrder (2 ^ (10 - b)) (SeventeenQuotient b)

private def order17408Families : Fin 5 → FiniteGrp.{0} → Prop :=
  ![HasNormalSylowTwo, ExtensionOfKernelOrder 512 (DihedralGroup 17), AffineCore 2, AffineCore 3, AffineCore 4]

private theorem order17408_cover (G : FiniteGrp.{0}) (hG : Nat.card G = 17408) :
    ∃ i, order17408Families i G := by
  classical
  by_cases h2 : HasNormalSylowTwo G
  · exact ⟨0, h2⟩
  let : Group.IsSolvable G := isSolvable_of_card_two_pow_mul_prime (p := 17) (a := 10)
    (by decide) (by decide) hG
  let B : Sylow 2 G := default
  obtain ⟨b, hb, hB, hdiv, φ, hinj, ⟨e⟩⟩ := solvable_prime_sylow_two_core_split B
    (p := 17) (a := 10) (by decide) hG
  have hb0 : b ≠ 0 := by
    rintro rfl
    have hi := B.normalCore.index_eq_card.trans hB
    rw [pow_zero, one_mul] at hi
    have hindex := (sylow_card_index_of_card_eq_prime_pow_mul (a := 10) (k := 17) B hG (by decide)).2
    have he := Subgroup.eq_of_index_dvd_index B.normalCore_le (by rw [hi, hindex])
    exact h2 ⟨B, he ▸ (inferInstance : B.normalCore.Normal)⟩
  have hb4 : b ≤ 4 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (by decide) hdiv)
  have hcore : Nat.card B.normalCore = 2 ^ (10 - b) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.two_pow_pos b) (by decide : 0 < 17))
    rw [← hB, ← B.normalCore.index_eq_card, B.normalCore.card_mul_index, hG]
    rw [B.normalCore.index_eq_card, hB, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hb]
    decide
  by_cases h1 : b = 1
  · subst b
    rcases order_twice_prime_models (p := 17) (by decide) (by decide) (G ⧸ B.normalCore) hB with ⟨⟨e'⟩⟩ | ⟨⟨e'⟩⟩
    · have hcyc : IsCyclic (G ⧸ B.normalCore) := isCyclic_of_surjective e'.symm e'.symm.surjective
      exact False.elim (h2 (exists_normal_sylow_two_of_cyclic_quotient B.normalCore
        (IsPGroup.of_card (n := 9) hcore) hcyc))
    · refine ⟨1, ?_⟩
      change ExtensionOfKernelOrder 512 (DihedralGroup 17) G
      rw [show (512 : ℕ) = Nat.card B.normalCore from hcore.symm]
      exact extensionOfKernelOrder_of_quotient B.normalCore e'
  have hex : ∃ χ : CyclicPrime (2 ^ b) →* MulAut (CyclicPrime 17), Function.Injective χ := ⟨φ, hinj⟩
  have hrep : Function.Injective (seventeenAction b) := by
    simpa only [seventeenAction, dite_eq_left hex] using hex.choose_spec
  obtain ⟨e'⟩ := semidirectProduct_mulEquiv_of_injective_actions φ (seventeenAction b) hinj hrep
  have hA : AffineCore b G := by
    unfold AffineCore
    rw [← hcore]
    exact extensionOfKernelOrder_of_quotient B.normalCore (e.trans e')
  rcases (show b = 2 ∨ b = 3 ∨ b = 4 by omega) with rfl | rfl | rfl
  · exact ⟨2,hA⟩
  · exact ⟨3,hA⟩
  · exact ⟨4,hA⟩

private theorem order17408_affine_le (b : ℕ) (hb : b ≤ 10) :
    gWith (AffineCore b) 17408 ≤ g (2 ^ (10 - b)) * 2 ^ ((10 - b) * (10 - b) + 3 * (10 - b)) := by
  have hn : 2 ^ (10 - b) * (17 * 2 ^ b) = 17408 := by
    rw [mul_comm 17, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hb]
    decide
  exact hn ▸ gWith_extensionOfKernelOrder_primeAffine_le (seventeenAction b) (by decide) (10 - b)

/-- The normal binary Sylow class and the four possible core quotients count all groups at order 17408. -/
theorem order17408_count_le : g 17408 ≤ 608546267162100111259471056549707776 := by
  have hc := Higman.gWith_le_sum_of_order_cover order17408Families (n := 17408)
    (P := fun _ => True) (fun G hG _ => order17408_cover G hG)
  have hsum : g 17408 ≤ gWith HasNormalSylowTwo 17408 +
      (gWith (ExtensionOfKernelOrder 512 (DihedralGroup 17)) 17408 +
        (gWith (AffineCore 2) 17408 + (gWith (AffineCore 3) 17408 + gWith (AffineCore 4) 17408))) := by
    simpa only [order17408Families, g, gWith, and_true, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one] using hc
  have hn := normal_sylow_two_17408_le.trans (Nat.mul_le_mul_left 2 order1024_classes_le_two_pow60)
  have hd := order17408_dihedral_le
  have ha := (order17408_affine_le 2 (by decide)).trans (Nat.mul_le_mul_right _ order256_count_le_1966301197)
  have hb := (order17408_affine_le 3 (by decide)).trans (Nat.mul_le_mul_right _ g_one_hundred_twenty_eight_le_73365)
  have he := (order17408_affine_le 4 (by decide)).trans (Nat.mul_le_mul_right _ g_sixty_four_le_267)
  omega

theorem order17408_count_le_two_pow_138 : g 17408 ≤ 2 ^ 138 :=
  order17408_count_le.trans (by decide)

end Erdos1160

/-- info: 'Erdos1160.order17408_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order17408_count_le
