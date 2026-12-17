module

public import Erdos1160.Order1024RankNineCentralCount
import all Erdos1160.Order17408Count
import all Erdos1160.PrimeAffineExtensionCount
public import Erdos1160.SolvablePrimeCoreSplit
public import Erdos1160.PrimeOddPartAffine
public import Erdos1160.Order1024ClassBound
import Erdos1160.CyclicQuotientNormalSylowTwo
import Erdos1160.TwicePrimeModels
import Erdos1160.Order3584NormalSylow
import all Erdos1160.Order3584RankEightDihedral
import all Erdos1160.Order2560Count
import Erdos1160.Order256RankBudget
import Erdos1160.OrderThreeHundredEightyFourRankFiveSharp
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

open CategoryTheory Finset GroupExtension

namespace Erdos1160

local instance order34816PrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance order34816PrimeSeventeen : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Seventeen first divides a binary general linear group in dimension eight. -/
private theorem seventeen_sylow_card_le_of_rank_eleven {N : Type*} [Group N] [Finite N] (hN : IsPGroup 2 N)
    (T : Sylow 17 (MulAut N)) (hr : Group.rank N ≤ 11) :
    Nat.card T ≤ 17 ^ (Group.rank N / 8) := by
  have h := Nat.le_of_dvd (pow_pos (by decide : 0 < 17) _)
    (card_sylow_mulAut_dvd_gl_prime_part (by decide : 17 ≠ 2) hN T)
  rw [Higman.factorization_glCard_odd_period (p := 17) (e := 8) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)] at h
  have hzero : ∀ i : Fin 2, i.val.factorial.factorization 17 = 0 := by decide +kernel
  rwa [hzero ⟨Group.rank N / 8, by omega⟩, add_zero] at h

private theorem normal_sylow_two_34816_le : gWith HasNormalSylowTwo 34816 ≤ 2 * g 2048 := by
  apply normal_sylow_two_prime_classes_le_of_representatives 17 11 2 (by decide)
  intro P hP
  let S : Sylow 17 (MulAut P) := default
  have hs := seventeen_sylow_card_le_of_rank_eleven (IsPGroup.of_card hP) S (rank_le_of_card_two_pow P hP)
  have hsize : Nat.card S ≤ 17 := hs.trans <| by
    have hr := rank_le_of_card_two_pow P (a := 11) hP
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

/-- The index-34 core quotient gives a dihedral extension over a kernel of order 1024. -/
private theorem order34816_dihedral_le :
    gWith (ExtensionOfKernelOrder 1024 (DihedralGroup 17)) 34816 ≤ 36328771438977082794788308890568097792 := by
  let P (N E : FiniteGrp.{0}) := Nonempty (GroupExtension N E (DihedralGroup 17))
  have hcount : gWith (ExtensionOfKernelOrder 1024 (DihedralGroup 17)) 34816 ≤ g 1024 * 31510186334294638592 := by
    apply gWith_by_kernel_le P
    · rintro _ _ _ e ⟨S⟩
      exact ⟨changeKernel e S⟩
    · intro N hN
      let R : Sylow 17 (MulAut N) := default
      have hr := rank_le_of_card_two_pow N (a := 10) hN
      have hS := seventeen_sylow_card_le_of_rank_eleven (IsPGroup.of_card (n := 10) hN) R (by omega)
      have hR : Nat.card R ≤ 17 :=
        hS.trans (Nat.pow_le_pow_right (by decide : 0 < 17) (show Group.rank N / 8 ≤ 1 by omega))
      have hc := gWith_dihedralPrime_fixed_kernel_le_frattini_involutions N (p := 17)
        (a := 10) (by decide) hN R
      have hnum : ∀ d : Fin 11,
          17 * (binaryInvolutionSum d.val * 2 ^ (d.val * (10 - d.val))) * 1024 ≤ 31510186334294638592 := by
        decide +kernel
      rw [hN] at hc
      exact hc.trans <| (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hR)).trans
        (hnum ⟨Group.rank N, by omega⟩)
  exact hcount.trans ((Nat.mul_le_mul_right _ order1024_classes_le_two_pow60).trans_eq (by decide))

private abbrev AffineCore34816 (b : ℕ) := ExtensionOfKernelOrder (2 ^ (11 - b)) (SeventeenQuotient b)

private def order34816Families : Fin 5 → FiniteGrp.{0} → Prop :=
  ![HasNormalSylowTwo, ExtensionOfKernelOrder 1024 (DihedralGroup 17), AffineCore34816 2, AffineCore34816 3, AffineCore34816 4]

private theorem order34816_cover (G : FiniteGrp.{0}) (hG : Nat.card G = 34816) :
    ∃ i, order34816Families i G := by
  classical
  by_cases h2 : HasNormalSylowTwo G
  · exact ⟨0, h2⟩
  let : Group.IsSolvable G := isSolvable_of_card_two_pow_mul_prime (p := 17) (a := 11)
    (by decide) (by decide) hG
  let B : Sylow 2 G := default
  obtain ⟨b, hb, hB, hdiv, φ, hinj, ⟨e⟩⟩ := solvable_prime_sylow_two_core_split B
    (p := 17) (a := 11) (by decide) hG
  have hb0 : b ≠ 0 := by
    rintro rfl
    have hi := B.normalCore.index_eq_card.trans hB
    rw [pow_zero, one_mul] at hi
    have hindex := (sylow_card_index_of_card_eq_prime_pow_mul (a := 11) (k := 17) B hG (by decide)).2
    have he := Subgroup.eq_of_index_dvd_index B.normalCore_le (by rw [hi, hindex])
    exact h2 ⟨B, he ▸ (inferInstance : B.normalCore.Normal)⟩
  have hb4 : b ≤ 4 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (by decide) hdiv)
  have hcore : Nat.card B.normalCore = 2 ^ (11 - b) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.two_pow_pos b) (by decide : 0 < 17))
    rw [← hB, ← B.normalCore.index_eq_card, B.normalCore.card_mul_index, hG]
    rw [B.normalCore.index_eq_card, hB, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hb]
    decide
  by_cases h1 : b = 1
  · subst b
    rcases order_twice_prime_models (p := 17) (by decide) (by decide) (G ⧸ B.normalCore) hB with ⟨⟨e'⟩⟩ | ⟨⟨e'⟩⟩
    · have hcyc : IsCyclic (G ⧸ B.normalCore) := isCyclic_of_surjective e'.symm e'.symm.surjective
      exact False.elim (h2 (exists_normal_sylow_two_of_cyclic_quotient B.normalCore
        (IsPGroup.of_card (n := 10) hcore) hcyc))
    · refine ⟨1, ?_⟩
      change ExtensionOfKernelOrder 1024 (DihedralGroup 17) G
      rw [show (1024 : ℕ) = Nat.card B.normalCore from hcore.symm]
      exact extensionOfKernelOrder_of_quotient B.normalCore e'
  have hex : ∃ χ : CyclicPrime (2 ^ b) →* MulAut (CyclicPrime 17), Function.Injective χ := ⟨φ, hinj⟩
  have hrep : Function.Injective (seventeenAction b) := by
    simpa only [seventeenAction, dite_eq_left hex] using hex.choose_spec
  obtain ⟨e'⟩ := semidirectProduct_mulEquiv_of_injective_actions φ (seventeenAction b) hinj hrep
  have hA : AffineCore34816 b G := by
    unfold AffineCore34816
    rw [← hcore]
    exact extensionOfKernelOrder_of_quotient B.normalCore (e.trans e')
  rcases (show b = 2 ∨ b = 3 ∨ b = 4 by omega) with rfl | rfl | rfl
  · exact ⟨2,hA⟩
  · exact ⟨3,hA⟩
  · exact ⟨4,hA⟩

section

variable {p u : ℕ}
variable (φ : Multiplicative (ZMod (2 ^ u)) →* MulAut (Multiplicative (ZMod p)))

local notation "Q" => Multiplicative (ZMod p) ⋊[φ] Multiplicative (ZMod (2 ^ u))

/-- A fixed binary kernel gives one normalized rotation action, one complement
action, and one full power value as a code for each extension class. -/
private theorem gWith_primeAffine_fixed_kernel_le_of_sylow
    (N : Type) [Group N] [Finite N] {r : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) (hN : Nat.card N = 2 ^ r) (R : Sylow p (MulAut N)) :
    gWith (fun E => Nonempty (GroupExtension N E Q))
      (Nat.card N * (p * 2 ^ u)) ≤ Nat.card R * Nat.card (MulAut N) * Nat.card N := by
  classical
  let : Finite (MulAut N) :=
    Finite.of_injective (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
  let P (E : FiniteGrp.{0}) := Nonempty (GroupExtension N E Q)
  let X := classesWith P (Nat.card N * (p * 2 ^ u))
  have hrep (x : X) : ∃ (E : FiniteGrp.{0}) (S : GroupExtension N E Q)
      (d : S.PrimeAffineLifts), S.conjAct d.rotation ∈ R.toSubgroup ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, ⟨S⟩⟩, hE⟩ := x.property
    obtain ⟨T, d, hd⟩ := exists_prime_affine_lifts_in_sylow φ hp2 hN S R
    exact ⟨E, T, d, hd, hE⟩
  choose E S d hd using hrep
  let encode (x : X) : (R × MulAut N) × N :=
    ((⟨(S x).conjAct (d x).rotation, (hd x).1⟩, (S x).conjAct (d x).complement), (d x).complementPower)
  have hinj : Function.Injective encode := by
    intro x y hxy
    have h := (d x).mulEquiv_of_same_data (d y)
      (congrArg (fun v : (R × MulAut N) × N => v.1.1.val) hxy)
      (congrArg (fun v : (R × MulAut N) × N => v.1.2) hxy)
      (congrArg Prod.snd hxy)
    apply Subtype.ext
    exact (hd x).2.symm.trans (((cls_eq_iff _ _).2 h).trans (hd y).2)
  calc
    _ = Nat.card X := rfl
    _ ≤ Nat.card ((R × MulAut N) × N) := Nat.card_le_card_of_injective encode hinj
    _ = Nat.card R * Nat.card (MulAut N) * Nat.card N := by
      rw [Nat.card_prod, Nat.card_prod]

end

private theorem order34816_affine_le (b : ℕ) (hb : b ≤ 11) :
    gWith (AffineCore34816 b) 34816 ≤
      g (2 ^ (11 - b)) * (17 * (2 ^ (11 - b)) ^ (11 - b) * 2 ^ (11 - b)) := by
  let r := 11 - b
  have hn : 2 ^ r * (17 * 2 ^ b) = 34816 := by
    dsimp [r]
    rw [mul_comm 17, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hb]
    decide
  apply gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E (SeventeenQuotient b)))
  · rintro _ _ _ e ⟨S⟩
    exact ⟨changeKernel e S⟩
  · intro N hN
    let R : Sylow 17 (MulAut N) := default
    have hr := rank_le_of_card_two_pow N (a := r) hN
    have hr11 : Group.rank N ≤ 11 := hr.trans (Nat.sub_le _ _)
    have hR := seventeen_sylow_card_le_of_rank_eleven (IsPGroup.of_card hN) R hr11
    have hs : Nat.card R ≤ 17 := hR.trans (Nat.pow_le_pow_right (by decide : 0 < 17)
      (show Group.rank N / 8 ≤ 1 by omega))
    have h := gWith_primeAffine_fixed_kernel_le_of_sylow (seventeenAction b) N (by decide) hN R
    rw [hN, hn] at h
    exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul hs (card_mulAut_le_of_card_two_pow N hN)))

/-- The normal binary Sylow class and the four possible core quotients count all groups at order 34816. -/
theorem order34816_count_le : g 34816 ≤ 5923671772288995125284931381118115087245312 := by
  have hc := Higman.gWith_le_sum_of_order_cover order34816Families (n := 34816)
    (P := fun _ => True) (fun G hG _ => order34816_cover G hG)
  have hsum : g 34816 ≤ gWith HasNormalSylowTwo 34816 +
      (gWith (ExtensionOfKernelOrder 1024 (DihedralGroup 17)) 34816 +
        (gWith (AffineCore34816 2) 34816 + (gWith (AffineCore34816 3) 34816 + gWith (AffineCore34816 4) 34816))) := by
    simpa only [order34816Families, g, gWith, and_true, Fin.sum_univ_succ, Fin.sum_univ_zero,
      add_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_fin_one] using hc
  have hn := normal_sylow_two_34816_le.trans (Nat.mul_le_mul_left 2 order2048_classes_le_of_order6144)
  have hd := order34816_dihedral_le
  have ha := (order34816_affine_le 2 (by decide)).trans (Nat.mul_le_mul_right _ order512_le_two_pow48)
  have hb := (order34816_affine_le 3 (by decide)).trans (Nat.mul_le_mul_right _ order256_count_le_1966301197)
  have he := (order34816_affine_le 4 (by decide)).trans (Nat.mul_le_mul_right _ g_one_hundred_twenty_eight_le_73365)
  omega

theorem order34816_count_lt_two_pow_143 : g 34816 < 2 ^ 143 :=
  lt_of_le_of_lt order34816_count_le (by decide)

end Erdos1160

/-- info: 'Erdos1160.order34816_count_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order34816_count_le
