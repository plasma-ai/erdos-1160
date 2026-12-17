module

public import Erdos1160.NormalPrime
import Erdos1160.OrderNinetySixComparison
import Erdos1160.OrderThreeExtensionCount
import Erdos1160.OrderThreeExtensionTransfer
import Erdos1160.OrderThreeSection

/-!
# Groups of order 288 with a normal subgroup of order three

The quotient action and the cube of a lift from a Sylow three subgroup
determine the extension.
-/

@[expose] public section

namespace Erdos1160

private theorem order_three_extensions_over_ninety_six_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 96) : gWith (ExtensionOfKernelOrder 3 Q) 288 ≤ 96 := by
  classical
  let C := CyclicPrime 3
  have hC : Nat.card C = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut C) := Finite.of_injective
    (fun e : MulAut C => (e : C → C)) DFunLike.coe_injective
  let : Finite (Q →* MulAut C) := Finite.of_injective
    (fun φ : Q →* MulAut C => (φ : Q → MulAut C)) DFunLike.coe_injective
  let P : Sylow 3 Q := default
  obtain ⟨hP, hi⟩ : Nat.card P = 3 ∧ P.index = 32 :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 32) hQ (by decide)
  have hact : Nat.card (Q →* MulAut C) ≤ 32 :=
    (card_actions_on_prime_le_index_of_coprime 3 (P : Subgroup Q)
      (by rw [hP]; decide)).trans_eq hi
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 3 (by rw [hP])
  have horder : orderOf (z : Q) = 3 := (Subgroup.orderOf_coe z).trans hz
  have hzP : Subgroup.zpowers (z : Q) = (P : Subgroup Q) := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, horder, hP]
  have hindex : (Subgroup.zpowers (z : Q)).index.Coprime 3 := by
    rw [hzP, hi]
    decide
  have hkill (φ : Q →* MulAut C) : Subgroup.zpowers (z : Q) ≤ φ.ker := by
    apply Subgroup.zpowers_le.mpr
    have hAut : Nat.card (MulAut C) = 2 := by
      rw [IsCyclic.card_mulAut, hC]
      decide
    have hd3 : orderOf (φ z) ∣ 3 := (orderOf_map_dvd φ _).trans horder.dvd
    have hd2 : orderOf (φ z) ∣ 2 := hAut ▸ orderOf_dvd_natCard (φ z)
    exact MonoidHom.mem_ker.mpr (orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes (by decide) hd3 hd2))
  let X := classesWith (ExtensionOfKernelOrder 3 Q) 288
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, cls E = x.val ∧
      Nonempty (GroupExtension C E Q) := by
    obtain ⟨E, ⟨_, N, hN, ⟨S⟩⟩, he⟩ := x.property
    exact ⟨E, he, ⟨changeKernel (mulEquivOfPrimeCardEq hC hN) S⟩⟩
  choose E hE S using hrep
  let encode (x : X) := ((S x).some.quotientActionOfCommKernel,
    (S x).some.orderThreeCube z)
  have hinj : Function.Injective encode := by
    intro x y h
    let A := (S x).some
    let B := (S y).some
    have ha : A.quotientActionOfCommKernel = B.quotientActionOfCommKernel :=
      congrArg Prod.fst h
    have hc : A.orderThreeCube z = B.orderThreeCube z := congrArg Prod.snd h
    have he := GroupExtension.Section.mulEquiv_of_same_action_and_data_on_subgroup
      (A.orderThreeSection z) (B.orderThreeSection z)
      (A.orderThreeSection_one horder) (B.orderThreeSection_one horder)
      A.quotientActionOfCommKernel A.conjAct_eq_quotientActionOfCommKernel_comp
      (by rw [ha]; exact B.conjAct_eq_quotientActionOfCommKernel_comp)
      (Subgroup.zpowers (z : Q)) (hkill _) hindex
      (GroupExtension.orderThreeSection_factorSet_eq_of_cube_eq A B horder hc)
    exact Subtype.ext ((hE x).symm.trans (((cls_eq_iff _ _).2 he).trans (hE y)))
  change Nat.card X ≤ 96
  calc
    _ ≤ Nat.card ((Q →* MulAut C) × C) := Nat.card_le_card_of_injective encode hinj
    _ = Nat.card (Q →* MulAut C) * 3 := by rw [Nat.card_prod, hC]
    _ ≤ 96 := Nat.mul_le_mul_right 3 hact

/-- At most 51,744 groups of order 288 have a normal subgroup of order three. -/
theorem gWith_normal_three_two_hundred_eighty_eight_le :
    gWith HasNormalThree 288 ≤ 51744 := by
  let R (E : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 96 ∧
    True ∧ ExtensionOfKernelOrder 3 Q E
  have hcover : classesWith HasNormalThree 288 ⊆ classesWith R 288 := by
    rintro _ ⟨G, ⟨hG, N, hNnormal, hN⟩, rfl⟩
    let : N.Normal := hNnormal
    have hQ : Nat.card (G ⧸ N) = 96 := by
      rw [← N.index_eq_card, N.index_eq_card_div, hG, hN]
    refine ⟨G, ⟨hG, FiniteGrp.of (G ⧸ N), hQ, trivial, ?_⟩, rfl⟩
    exact hN ▸ extensionOfKernelOrder_of_quotient N (MulEquiv.refl _)
  have h := gWith_extensionOfKernelOrder_by_restricted_quotient_le (fun _ => True)
    3 96 96 (fun Q hQ _ => order_three_extensions_over_ninety_six_le Q hQ)
  have hg : gWith (fun _ => True) 96 = g 96 := by simp [gWith, g]
  rw [hg] at h
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    (h.trans (Nat.mul_le_mul_right 96 g_ninety_six_le_five_hundred_thirty_nine))

/-- info: 'Erdos1160.gWith_normal_three_two_hundred_eighty_eight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gWith_normal_three_two_hundred_eighty_eight_le

end Erdos1160
