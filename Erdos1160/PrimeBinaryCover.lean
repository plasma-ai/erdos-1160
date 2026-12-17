module

public import Erdos1160.BinaryInvolutionSum
public import Erdos1160.BinaryOddSylowAut
public import Erdos1160.PowerMonotone
public import Erdos1160.PrimeAffineExtensionCount
public import Erdos1160.PrimeOddPartAffine
public import Erdos1160.SolvablePrimeCoreSplit

import Erdos1160.CyclicQuotientNormalSylowTwo
import all Erdos1160.FiniteRangeTransferSieve
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.Order1024ClassBound
import Erdos1160.Order1024RankNineCentralCount
import all Erdos1160.Order34816Count
import all Erdos1160.Order3584RankEightDihedral
import Erdos1160.TwicePrimeModels

/-!
# A count by the Sylow two core at prime odd part

The action on the cosets of a Sylow two-subgroup has image of order
`2 ^ b * p`. The case `b = 0` gives a normal Sylow two-subgroup. At
`b = 1` we use the involution count for a dihedral quotient. The larger
images have smaller kernels, so the full automorphism bound suffices.
-/

@[expose] public section

open CategoryTheory Finset GroupExtension

namespace Erdos1160

namespace PrimeBinary

variable {p a : ℕ} [Fact p.Prime]

/-- Count the possible actions on a normal Sylow two-subgroup. -/
theorem normal_le (hp2 : p ≠ 2) {L : ℕ}
    (hL : ∀ P : FiniteGrp.{0}, Nat.card P = 2 ^ a → ∀ S : Sylow p (MulAut P), Nat.card S ≤ L) :
    gWith HasNormalSylowTwo (p * 2 ^ a) ≤ L * g (2 ^ a) := by
  have hp : p.Prime := Fact.out
  apply normal_sylow_two_prime_classes_le_of_representatives p a L hp2
  intro P hP
  let S : Sylow p (MulAut P) := default
  have hs := hL P hP S
  let : Finite (MulAut P) := Finite.of_injective (fun e : MulAut P => (e : P → P))
    DFunLike.coe_injective
  let : Finite (Subgroup S.toSubgroup) :=
    Finite.of_injective (fun H : Subgroup S.toSubgroup => (H : Set S.toSubgroup))
      SetLike.coe_injective
  let C := Multiplicative (ZMod p)
  have hC : Nat.card C = p := by simp [C]
  obtain ⟨ψ, hψ⟩ := exists_prime_action_representatives_in_sylow hC S
  let A := Option {H : Subgroup S.toSubgroup // Nat.card H = p}
  refine ⟨A, inferInstance, ψ, ?_, hψ⟩
  have hcount := prime_subgroups_card_bound (G := S.toSubgroup) (p := p)
  rw [show Nat.card A = Nat.card {H : Subgroup S.toSubgroup // Nat.card H = p} + 1 by
    exact Finite.card_option]
  have hmul := Nat.mul_le_mul_right (Nat.card {H : Subgroup S.toSubgroup // Nat.card H = p})
    (show 1 ≤ p - 1 by have := hp.two_le; omega)
  rw [one_mul] at hmul
  exact ((Nat.add_le_add_right hmul 1).trans hcount).trans hs

/-- Choose a faithful cyclic action when one exists. -/
noncomputable def action (p b : ℕ) : CyclicPrime (2 ^ b) →* MulAut (CyclicPrime p) := by
  classical
  exact if h : ∃ φ : CyclicPrime (2 ^ b) →* MulAut (CyclicPrime p), Function.Injective φ
    then h.choose else 1

private def family (p a b : ℕ) : FiniteGrp.{0} → Prop :=
  if b = 0 then HasNormalSylowTwo else
  if b = 1 then ExtensionOfKernelOrder (2 ^ (a - 1)) (DihedralGroup p) else
  ExtensionOfKernelOrder (2 ^ (a - b)) (CyclicPrime p ⋊[action p b] CyclicPrime (2 ^ b))

private theorem cover (hp2 : p ≠ 2) (G : FiniteGrp.{0}) (hG : Nat.card G = 2 ^ a * p) :
    ∃ b : {i : Fin (a + 1) // 2 ^ i.val ∣ p - 1}, family p a b.val.val G := by
  classical
  have hp : p.Prime := Fact.out
  by_cases h2 : HasNormalSylowTwo G
  · exact ⟨⟨⟨0, Nat.zero_lt_succ a⟩, by simp⟩, by simpa only [family, ite_true]⟩
  let : Group.IsSolvable G := isSolvable_of_card_two_pow_mul_prime hp hp2 hG
  let B : Sylow 2 G := default
  obtain ⟨b, hb, hB, hdiv, φ, hinj, ⟨e⟩⟩ :=
    solvable_prime_sylow_two_core_split B (p := p) (a := a) hp2 hG
  have hb0 : b ≠ 0 := by
    rintro rfl
    have hi := B.normalCore.index_eq_card.trans hB
    rw [pow_zero, one_mul] at hi
    have hindex := (sylow_card_index_of_card_eq_prime_pow_mul B hG
      (hp.odd_of_ne_two hp2).not_two_dvd_nat).2
    have he := Subgroup.eq_of_index_dvd_index B.normalCore_le (by rw [hi, hindex])
    exact h2 ⟨B, he ▸ (inferInstance : B.normalCore.Normal)⟩
  have hcore : Nat.card B.normalCore = 2 ^ (a - b) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.two_pow_pos b) hp.pos)
    rw [← hB, ← B.normalCore.index_eq_card, B.normalCore.card_mul_index, hG]
    rw [B.normalCore.index_eq_card, hB, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hb]
  refine ⟨⟨⟨b, by omega⟩, hdiv⟩, ?_⟩
  simp only [family, ite_eq_right hb0]
  by_cases h1 : b = 1
  · subst b
    rw [ite_eq_left rfl]
    rcases order_twice_prime_models hp hp2 (G ⧸ B.normalCore) hB with ⟨⟨e'⟩⟩ | ⟨⟨e'⟩⟩
    · have hcyc : IsCyclic (G ⧸ B.normalCore) :=
        isCyclic_of_surjective e'.symm e'.symm.surjective
      exact (h2 (exists_normal_sylow_two_of_cyclic_quotient B.normalCore
        (IsPGroup.of_card hcore) hcyc)).elim
    rw [← hcore]
    exact extensionOfKernelOrder_of_quotient B.normalCore e'
  rw [ite_eq_right h1, ← hcore]
  have hex : ∃ ψ : CyclicPrime (2 ^ b) →* MulAut (CyclicPrime p), Function.Injective ψ :=
    ⟨φ, hinj⟩
  have hrep : Function.Injective (action p b) := by
    simpa only [action, dite_eq_left hex] using hex.choose_spec
  obtain ⟨e'⟩ := semidirectProduct_mulEquiv_of_injective_actions φ (action p b) hinj hrep
  exact extensionOfKernelOrder_of_quotient B.normalCore (e.trans e')

private theorem dihedral_le (hp2 : p ≠ 2) {D : ℕ} (ha : 0 < a)
    (hD : ∀ d ≤ a - 1, 4 ^ (a - 1) *
      (binaryInvolutionSum d * 2 ^ (d * (a - 1 - d))) * 2 ^ (a - 1) ≤ D) :
    gWith (ExtensionOfKernelOrder (2 ^ (a - 1)) (DihedralGroup p)) (2 ^ a * p) ≤
      g (2 ^ (a - 1)) * D := by
  apply gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E (DihedralGroup p)))
  · rintro _ _ _ e ⟨S⟩
    exact ⟨changeKernel e S⟩
  · intro N hN
    let R : Sylow p (MulAut N) := default
    have hR := card_sylow_odd_prime_mulAut_le_four_pow hp2 hN R
    have h := gWith_dihedralPrime_fixed_kernel_le_frattini_involutions N hp2 hN R
    have hn : 2 ^ (a - 1) * (2 * p) = 2 ^ a * p := by
      rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel ha]
    rw [hN, hn] at h
    exact h.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hR)).trans
      (hD _ (rank_le_of_card_two_pow N hN)))

private theorem affine_le (hp2 : p ≠ 2) {b L : ℕ} (hb : b ≤ a)
    (hL : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ (a - b) →
      ∀ R : Sylow p (MulAut N), Nat.card R ≤ L) :
    gWith (ExtensionOfKernelOrder (2 ^ (a - b))
      (CyclicPrime p ⋊[action p b] CyclicPrime (2 ^ b))) (2 ^ a * p) ≤
      g (2 ^ (a - b)) * (L * (2 ^ (a - b)) ^ (a - b) * 2 ^ (a - b)) := by
  let Q := CyclicPrime p ⋊[action p b] CyclicPrime (2 ^ b)
  have hn : 2 ^ (a - b) * (p * 2 ^ b) = 2 ^ a * p := by
    rw [mul_comm p, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hb]
  apply gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E Q))
  · rintro _ _ _ e ⟨S⟩
    exact ⟨changeKernel e S⟩
  · intro N hN
    let R : Sylow p (MulAut N) := default
    have h := gWith_primeAffine_fixed_kernel_le_of_sylow (action p b) N hp2 hN R
    rw [hN, hn] at h
    exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (hL N hN R)
      (card_mulAut_le_of_card_two_pow N hN)))

/-- One bound for each possible quotient in the coset action. -/
theorem count_le_of_branches (hp2 : p ≠ 2) {B : ℕ}
    (hn : gWith HasNormalSylowTwo (p * 2 ^ a) ≤ B)
    (hd : 0 < a → gWith (ExtensionOfKernelOrder (2 ^ (a - 1)) (DihedralGroup p)) (2 ^ a * p) ≤ B)
    (hf : ∀ b, 2 ≤ b → b ≤ a → 4 ∣ p - 1 →
      gWith (ExtensionOfKernelOrder (2 ^ (a - b))
        (CyclicPrime p ⋊[action p b] CyclicPrime (2 ^ b))) (2 ^ a * p) ≤ B) :
    g (2 ^ a * p) ≤ (a + 1) * B := by
  classical
  let I := {i : Fin (a + 1) // 2 ^ i.val ∣ p - 1}
  let F (b : I) := family p a b.val.val
  have h := Higman.gWith_le_sum_of_order_cover F (n := 2 ^ a * p) (P := fun _ => True)
    (fun G hG _ => cover hp2 G hG)
  have hs : g (2 ^ a * p) ≤ ∑ i, gWith (F i) (2 ^ a * p) := by
    simpa only [g, gWith, and_true] using h
  have hi : Fintype.card I ≤ a + 1 := by
    simpa only [Fintype.card_fin] using
      Fintype.card_subtype_le (fun i : Fin (a + 1) => 2 ^ i.val ∣ p - 1)
  refine hs.trans ((sum_le_sum (g := fun _ => B) ?_).trans ?_)
  · rintro ⟨⟨b, hb⟩, hdiv⟩ _
    change gWith (family p a b) _ ≤ B
    change 2 ^ b ∣ p - 1 at hdiv
    by_cases hb0 : b = 0
    · rw [hb0, family, ite_eq_left rfl, mul_comm (2 ^ a)]
      exact hn
    rw [family, ite_eq_right hb0]
    by_cases hb1 : b = 1
    · rw [ite_eq_left hb1]
      exact hd (by omega)
    rw [ite_eq_right hb1]
    have h4 : 4 ∣ p - 1 := (pow_dvd_pow 2 (show 2 ≤ b by omega)).trans hdiv
    exact hf b (by omega) (by omega) h4
  · rw [sum_const, card_univ, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hi

private theorem binary_twelve : g (2 ^ 12) ≤ 2 ^ 120 := by
  have h := FiniteRange.preceding_le (q := 4096) (by decide) (by decide)
  exact h.trans (by decide +kernel)

theorem binary_eleven : g (2 ^ 11) ≤ 2 ^ 91 :=
  order2048_classes_le_of_order6144.trans (by decide)

/-- For kernels up to order 4096, uniform action counts suffice. -/
theorem through_twelve (hp2 : p ≠ 2) (ha : a ≤ 12) : g (2 ^ a * p) < g (2 ^ 16) := by
  refine lt_of_le_of_lt (count_le_of_branches (a := a) (B := 2 ^ 190) hp2 ?_ ?_ ?_) ?_
  · apply (normal_le hp2 (fun _ hP S => card_sylow_odd_prime_mulAut_le_four_pow hp2 hP S)).trans
    exact (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ha)
      ((g_pow_mono ha).trans binary_twelve)).trans (by decide)
  · intro ha'
    apply (dihedral_le hp2 ha' (D := 2 ^ 99) ?_).trans
    · exact (Nat.mul_le_mul_right _ ((g_pow_mono (by omega : a - 1 ≤ 11)).trans
        binary_eleven)).trans (by decide)
    intro d hd
    have h : ∀ i : Fin 12, 4 ^ 11 *
        (binaryInvolutionSum i.val * 2 ^ (i.val * (11 - i.val))) * 2 ^ 11 ≤ 2 ^ 99 := by
      decide +kernel
    apply le_trans _ (h ⟨d, by omega⟩)
    dsimp only
    have : a - 1 ≤ 11 := by omega
    gcongr
  · intro b hb hba _
    have hr : a - b ≤ 10 := by omega
    apply (affine_le hp2 hba (L := 4 ^ 10) (fun _ hN R =>
      (card_sylow_odd_prime_mulAut_le_four_pow hp2 hN R).trans
        (Nat.pow_le_pow_right (by decide) hr))).trans
    apply le_trans _ (show 2 ^ 60 * (4 ^ 10 * (2 ^ 10) ^ 10 * 2 ^ 10) ≤ 2 ^ 190 by decide)
    refine Nat.mul_le_mul ((g_pow_mono hr).trans order1024_classes_le_two_pow60) ?_
    rw [← pow_mul, ← pow_mul]
    gcongr
  · exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.succ_le_succ ha))
      (lt_of_lt_of_le (by decide +kernel) (Higman.higmanLowerBoundEval_le 16))

end PrimeBinary

end Erdos1160

/-- info: 'Erdos1160.PrimeBinary.through_twelve' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.PrimeBinary.through_twelve
