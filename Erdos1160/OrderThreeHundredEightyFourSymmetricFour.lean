module

public import Erdos1160.ElementarySixteenTriangleActions
public import Erdos1160.OrderSixteenSymmetricActionBudget
import Erdos1160.CubicElementRepresentatives
import all Erdos1160.OrderNinetySixSymmetricFour
import all Erdos1160.OrderThirtyTwoMarkedCoordinates
import all Erdos1160.SymmetricFourCentralExtension

/-!
# Symmetric quotients at order three hundred eighty-four

The fourteen order-sixteen models cover the kernels. The elementary
abelian kernel uses the simultaneous triangle action count. The other
kernels use generator images and the center sizes of their tables.
-/

@[expose] public section

open CategoryTheory Equiv

namespace Erdos1160

private abbrev ElementaryCoordinates := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2
private abbrev ElementarySixteen := Multiplicative ElementaryCoordinates
private abbrev SymmetricQuotient := Perm (Fin 4)

private def binaryDigit (a : ℕ) : ZMod 2 :=
  ⟨a % 2, Nat.mod_lt _ (by decide)⟩

private def elementaryBits (a : Fin 16) : ElementaryCoordinates :=
  (binaryDigit a.val, binaryDigit (a.val / 2), binaryDigit (a.val / 4), binaryDigit (a.val / 8))

private def elementaryLabel (v : ElementaryCoordinates) : Fin 16 :=
  ⟨(v.1.val + 2 * v.2.1.val + 4 * v.2.2.1.val + 8 * v.2.2.2.val) % 16,
    Nat.mod_lt _ (by decide)⟩

private def elementaryKernelEquiv : OrderThirtyTwoQuotient 7 ≃* ElementarySixteen where
  toFun a := Multiplicative.ofAdd (elementaryBits a)
  invFun a := elementaryLabel a.toAdd
  left_inv := by change ∀ a : Fin 16, elementaryLabel (elementaryBits a) = a; decide +kernel
  right_inv := by change ∀ a : ElementaryCoordinates, elementaryBits (elementaryLabel a) = a; decide +kernel
  map_mul' := by
    change ∀ a b : Fin 16, elementaryBits (orderSixteenCocycleParentMul 7 a b) =
      elementaryBits a + elementaryBits b
    decide +kernel

private theorem extension_classes_transport {N K : Type} [Group N] [Group K]
    (e : N ≃* K) :
    classesWith (fun G => Nonempty (GroupExtension N G SymmetricQuotient)) 384 ⊆
      classesWith (fun G => Nonempty (GroupExtension K G SymmetricQuotient)) 384 := by
  rintro _ ⟨G, ⟨hG, ⟨S⟩⟩, rfl⟩
  exact ⟨G, ⟨hG, ⟨changeKernel e.symm S⟩⟩, rfl⟩

private theorem gWith_elementary_sixteen_kernel_le :
    gWith (fun G => Nonempty (GroupExtension ElementarySixteen G SymmetricQuotient)) 384 ≤
      254208 := by
  have hN : Nat.card ElementarySixteen = 16 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_zmod]
  obtain ⟨I, hI, rep, hrep, hcover⟩ := exists_elementary_sixteen_triangle_action_representatives
  let : Finite I := hI
  have hcenter : Nat.card (Subgroup.center ElementarySixteen) ≤ 16 :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans_eq hN
  exact (gWith_two_three_four_kernel_sixteen_le hN twoPermutation_sq threePermutation_cube
    two_mul_threePermutation_fourth symmetric_four_two_three_generates rep hcover).trans
    (Nat.mul_le_mul hrep (Nat.pow_le_pow_left hcenter 2))

private theorem action_intertwines_of_conj {N : Type} [Group N] {e α β : MulAut N}
    (h : MulAut.conj e α = β) (x : N) : e (α x) = β (e x) := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at h
  exact DFunLike.congr_fun h x

private theorem gWith_nonElementary_sixteen_kernel_le (i : Fin 14) (hi : i ≠ 7) :
    gWith (fun G => Nonempty (GroupExtension (OrderThirtyTwoQuotient i) G SymmetricQuotient)) 384 ≤
      orderSixteenInnerSquareActionCap i * 3 * orderSixteenCenterCap i ^ 2 := by
  let N := OrderThirtyTwoQuotient i
  let A := {a : MulAut N // ∃ u : N, a ^ 2 = MulAut.conj u}
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
    DFunLike.coe_injective
  obtain ⟨rep, hrep⟩ := exists_cubic_element_conjugacy_cover
    (nine_not_dvd_card_mulAut_orderSixteen_nonElementary i hi)
  let actions (j : A × Fin 3) (t : Bool) := if t then rep j.2 else j.1.val
  have hN : Nat.card N = 16 := Nat.card_fin 16
  have h := gWith_two_three_four_kernel_sixteen_le hN twoPermutation_sq threePermutation_cube
    two_mul_threePermutation_fourth symmetric_four_two_three_generates actions ?_
  · rw [Nat.card_prod, Nat.card_fin] at h
    exact h.trans (Nat.mul_le_mul
      (Nat.mul_le_mul_right 3 (card_orderSixteen_inner_square_le i hi))
      (Nat.pow_le_pow_left (card_orderSixteen_center_le i) 2))
  · intro d hd
    obtain ⟨j, e, he⟩ := hrep (d.action true) hd.action_cube
    let a := MulAut.conj e (d.action false)
    have ha : a ^ 2 = MulAut.conj (e d.square) := by
      change (MulAut.conj e (d.action false)) ^ 2 = _
      rw [← map_pow, hd.square_inner]
      ext x
      change e (d.square * e.symm x * d.square⁻¹) = e d.square * x * (e d.square)⁻¹
      simp
    refine ⟨(⟨a, e d.square, ha⟩, j), e, fun t n => ?_⟩
    cases t
    · exact action_intertwines_of_conj rfl n
    · exact action_intertwines_of_conj he n

/-- At most 333504 isomorphism classes of groups of order 384 have a
symmetric quotient with kernel of order sixteen. -/
theorem gWith_symmetric_four_kernel_sixteen_le :
    gWith (ExtensionOfKernelOrder 16 (Perm (Fin 4))) 384 ≤ 333504 := by
  classical
  let X := classesWith (ExtensionOfKernelOrder 16 SymmetricQuotient) 384
  let A := classesWith (fun G => Nonempty (GroupExtension ElementarySixteen G SymmetricQuotient)) 384
  let I := {i : Fin 14 // i ≠ 7}
  let B (i : I) :=
    classesWith (fun G => Nonempty (GroupExtension (OrderThirtyTwoQuotient i.val) G SymmetricQuotient)) 384
  have hcover (x : X) : (x.val ∈ A) ∨ ∃ i : I, x.val ∈ B i := by
    obtain ⟨G, ⟨hG, N, hN, ⟨S⟩⟩, hcls⟩ := x.property
    obtain ⟨i, ⟨e⟩⟩ := order_thirty_two_parent_of_quotient N hN
    by_cases hi : i = 7
    · subst i
      exact Or.inl (extension_classes_transport (e.trans elementaryKernelEquiv)
        ⟨G, ⟨hG, ⟨S⟩⟩, hcls⟩)
    · exact Or.inr ⟨⟨i, hi⟩, extension_classes_transport e ⟨G, ⟨hG, ⟨S⟩⟩, hcls⟩⟩
  let code (x : X) : A ⊕ (Σ i : I, B i) :=
    if h : x.val ∈ A then Sum.inl ⟨x.val, h⟩ else
      let hx := (hcover x).resolve_left h
      Sum.inr ⟨hx.choose, x.val, hx.choose_spec⟩
  let decode : A ⊕ (Σ i : I, B i) → _ :=
    Sum.elim Subtype.val (fun v => v.2.val)
  have hcode : Function.Injective code := by
    intro x y h
    have hdecode (x : X) : decode (code x) = x.val := by
      dsimp only [code]
      split <;> rfl
    exact Subtype.ext ((hdecode x).symm.trans ((congrArg decode h).trans (hdecode y)))
  let : Finite A := classesWith_finite _ _
  let (i : I) : Finite (B i) := classesWith_finite _ _
  calc
    X.ncard ≤ Nat.card (A ⊕ (Σ i : I, B i)) := Nat.card_le_card_of_injective code hcode
    _ = A.ncard + ∑ i : I, (B i).ncard := by
      rw [Nat.card_sum, Nat.card_sigma]
      rfl
    _ ≤ 254208 + ∑ i : I, orderSixteenInnerSquareActionCap i.val * 3 *
          orderSixteenCenterCap i.val ^ 2 :=
      Nat.add_le_add gWith_elementary_sixteen_kernel_le
        (Finset.sum_le_sum fun i _ => gWith_nonElementary_sixteen_kernel_le i.val i.property)
    _ ≤ 333504 := Nat.add_le_add_left orderSixteen_nonElementary_action_budget _

/-- info: 'Erdos1160.gWith_symmetric_four_kernel_sixteen_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms gWith_symmetric_four_kernel_sixteen_le

end Erdos1160
