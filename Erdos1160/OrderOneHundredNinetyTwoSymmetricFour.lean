module

public import Erdos1160.TwoThreeFourKernelEightCount
import Erdos1160.CubicElementRepresentatives
import Erdos1160.EightAutomorphismOrder
import Erdos1160.ElementaryEightPairActions
import Erdos1160.OrderEight
import Erdos1160.OrderEightAutomorphismCount
import Erdos1160.QuaternionEightCount
import all Erdos1160.OrderNinetySixSymmetricFour
import all Erdos1160.SymmetricFourCentralExtension

/-!
# Symmetric quotients at order one hundred ninety-two

The five groups of order eight give the possible kernels.
A list of pairs of lift actions and the sizes of the center fibers
give a separate count for each kernel.
-/

@[expose] public section

open CategoryTheory Equiv

namespace Erdos1160

private abbrev SymmetricFour192 := Perm (Fin 4)
private abbrev CyclicEight192 := Multiplicative (ZMod 8)
private abbrev CyclicFourTimesTwo192 := Multiplicative (ZMod 4 × ZMod 2)
private abbrev ElementaryEight192 := Multiplicative (Fin 3 → ZMod 2)

private theorem action_intertwines_of_conj {N : Type} [Group N] {e α β : MulAut N}
    (h : MulAut.conj e α = β) (x : N) : e (α x) = β (e x) := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at h
  exact DFunLike.congr_fun h x

private theorem gWith_symmetric_four_kernel_of_actions_le {N I : Type} [Group N] [Finite N] [Finite I]
    (hN : Nat.card N = 8) (action : I → Bool → MulAut N)
    (hcover : ∀ d : TwoThreeFourLiftData N, d.InnerAdmissible →
      ∃ i, ∃ e : MulAut N, ∀ t n, e (d.action t n) = action i t (e n)) :
    gWith (fun G => Nonempty (GroupExtension N G SymmetricFour192)) 192 ≤
      Nat.card I * Nat.card (Subgroup.center N) ^ 2 :=
  gWith_two_three_four_kernel_eight_le hN twoPermutation_sq threePermutation_cube
    two_mul_threePermutation_fourth symmetric_four_two_three_generates action hcover

private theorem gWith_symmetric_four_kernel_no_cubic_action_le {N : Type} [Group N] [Finite N]
    (hN : Nat.card N = 8) (hAut : ¬ 3 ∣ Nat.card (MulAut N)) :
    gWith (fun G => Nonempty (GroupExtension N G SymmetricFour192)) 192 ≤
      Nat.card (MulAut N) * Nat.card (Subgroup.center N) ^ 2 := by
  let : Finite (MulAut N) := Finite.of_injective (fun f : MulAut N => (f : N → N))
    DFunLike.coe_injective
  let action (α : MulAut N) (t : Bool) := if t then 1 else α
  apply gWith_symmetric_four_kernel_of_actions_le hN action
  intro d hd
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcube : d.action true = 1 := by
    by_contra hne
    have ho : orderOf (d.action true) = 3 := orderOf_eq_prime hd.action_cube hne
    exact hAut (ho ▸ orderOf_dvd_natCard (d.action true))
  refine ⟨d.action false, 1, fun t x => ?_⟩
  cases t
  · rfl
  · simp [action, hcube]

private theorem gWith_symmetric_four_kernel_cubic_action_le {N : Type} [Group N] [Finite N]
    (hN : Nat.card N = 8) :
    gWith (fun G => Nonempty (GroupExtension N G SymmetricFour192)) 192 ≤
      (Nat.card (MulAut N) * 3) * Nat.card (Subgroup.center N) ^ 2 := by
  let : Finite (MulAut N) := Finite.of_injective (fun f : MulAut N => (f : N → N))
    DFunLike.coe_injective
  obtain ⟨rep, hrep⟩ := exists_cubic_element_conjugacy_cover
    (nine_not_dvd_card_mulAut_order_eight hN)
  let action (i : MulAut N × Fin 3) (t : Bool) := if t then rep i.2 else i.1
  have h := gWith_symmetric_four_kernel_of_actions_le hN action ?_
  · simpa only [Nat.card_prod, Nat.card_fin] using h
  · intro d hd
    obtain ⟨i, e, he⟩ := hrep (d.action true) hd.action_cube
    refine ⟨(MulAut.conj e (d.action false), i), e, fun t n => ?_⟩
    cases t
    · exact action_intertwines_of_conj rfl n
    · exact action_intertwines_of_conj he n

private theorem card_center_le_order_eight {N : Type} [Group N] [Finite N]
    (hN : Nat.card N = 8) : Nat.card (Subgroup.center N) ≤ 8 :=
  (Nat.card_le_card_of_injective (fun x : Subgroup.center N => (x : N))
    Subtype.val_injective).trans_eq hN

private theorem gWith_symmetric_four_elementary_eight_le :
    gWith (fun G => Nonempty (GroupExtension ElementaryEight192 G SymmetricFour192)) 192 ≤ 320 := by
  have hN : Nat.card ElementaryEight192 = 8 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    decide
  obtain ⟨rep, hrep⟩ := exists_elementary_eight_pair_action_representatives
  have h := gWith_symmetric_four_kernel_of_actions_le hN rep ?_
  · exact h.trans (by
      rw [Nat.card_fin]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (card_center_le_order_eight hN) 2))
  · intro d hd
    have hinner (n : ElementaryEight192) : MulAut.conj n = 1 := by
      apply MulEquiv.ext
      intro x
      change n * x * n⁻¹ = x
      rw [mul_comm n x, mul_inv_cancel_right]
    obtain ⟨i, e, he₀, he₁⟩ := hrep (d.action false) (d.action true)
      (hd.square_inner.trans (hinner _)) hd.action_cube (hd.fourth_inner.trans (hinner _))
    refine ⟨i, e, fun t n => ?_⟩
    cases t
    · exact action_intertwines_of_conj he₀ n
    · exact action_intertwines_of_conj he₁ n

/-- At most 1408 classes of order 192 have a symmetric quotient
with kernel of order eight. -/
theorem gWith_symmetric_four_kernel_eight_le :
    gWith (ExtensionOfKernelOrder 8 (Perm (Fin 4))) 192 ≤ 1408 := by
  let A := classesWith (fun G => Nonempty (GroupExtension CyclicEight192 G SymmetricFour192)) 192
  let B := classesWith (fun G => Nonempty (GroupExtension CyclicFourTimesTwo192 G SymmetricFour192)) 192
  let C := classesWith (fun G => Nonempty (GroupExtension ElementaryEight192 G SymmetricFour192)) 192
  let D := classesWith (fun G => Nonempty (GroupExtension (DihedralGroup 4) G SymmetricFour192)) 192
  let E := classesWith (fun G => Nonempty (GroupExtension (QuaternionGroup 2) G SymmetricFour192)) 192
  have hsub : classesWith (ExtensionOfKernelOrder 8 SymmetricFour192) 192 ⊆
      A ∪ (B ∪ (C ∪ (D ∪ E))) := by
    rintro _ ⟨G, ⟨hG, N, hN, ⟨S⟩⟩, rfl⟩
    rcases order_eight_models N hN with e | e | e | e | e <;> obtain ⟨e⟩ := e
    · exact Or.inl ⟨G, ⟨hG, ⟨changeKernel e.symm S⟩⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨G, ⟨hG, ⟨changeKernel e.symm S⟩⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, ⟨changeKernel e.symm S⟩⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, ⟨changeKernel e.symm S⟩⟩, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨G, ⟨hG, ⟨changeKernel e.symm S⟩⟩, rfl⟩)))
  have hC8 : Nat.card CyclicEight192 = 8 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hC42 : Nat.card CyclicFourTimesTwo192 = 8 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod]
  have hD8 : Nat.card (DihedralGroup 4) = 8 := by
    rw [Nat.card_eq_fintype_card, DihedralGroup.card]
  have hQ8 : Nat.card (QuaternionGroup 2) = 8 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
  have hA : A.ncard ≤ 256 :=
    (gWith_symmetric_four_kernel_no_cubic_action_le hC8 three_not_dvd_card_mulAut_cyclic_eight).trans
      (Nat.mul_le_mul card_mulAut_cyclic_eight_le (Nat.pow_le_pow_left (card_center_le_order_eight hC8) 2))
  have hB : B.ncard ≤ 512 :=
    (gWith_symmetric_four_kernel_no_cubic_action_le hC42
      three_not_dvd_card_mulAut_cyclic_four_times_two).trans
      (Nat.mul_le_mul card_mulAut_cyclic_four_times_two_le
        (Nat.pow_le_pow_left (card_center_le_order_eight hC42) 2))
  have hC : C.ncard ≤ 320 := gWith_symmetric_four_elementary_eight_le
  have hD : D.ncard ≤ 32 :=
    (gWith_symmetric_four_kernel_no_cubic_action_le hD8 three_not_dvd_card_mulAut_dihedral_four).trans
      (Nat.mul_le_mul card_mulAut_dihedral_four_le (Nat.pow_le_pow_left card_center_dihedral_four_le 2))
  have hE : E.ncard ≤ 288 :=
    (gWith_symmetric_four_kernel_cubic_action_le hQ8).trans
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ card_mulAut_quaternion_two_le)
        (Nat.pow_le_pow_left card_center_quaternion_two_le 2))
  have hfin : (A ∪ (B ∪ (C ∪ (D ∪ E)))).Finite :=
    (classesWith_finite _ _).union ((classesWith_finite _ _).union
      ((classesWith_finite _ _).union ((classesWith_finite _ _).union (classesWith_finite _ _))))
  have hle := Set.ncard_le_ncard hsub hfin
  have hAB := Set.ncard_union_le A (B ∪ (C ∪ (D ∪ E)))
  have hBC := Set.ncard_union_le B (C ∪ (D ∪ E))
  have hCD := Set.ncard_union_le C (D ∪ E)
  have hDE := Set.ncard_union_le D E
  change (classesWith (ExtensionOfKernelOrder 8 SymmetricFour192) 192).ncard ≤ 1408
  omega

/-- info: 'Erdos1160.gWith_symmetric_four_kernel_eight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gWith_symmetric_four_kernel_eight_le

end Erdos1160
