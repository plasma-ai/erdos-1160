module

public import Erdos1160.OrderFourHundredEighty
import all Erdos1160.OrderFourHundredEightyElementarySixteen
import all Erdos1160.OrderFourHundredEightyNormalPrime
import all Erdos1160.GroupExtensionQuotientCount
import all Erdos1160.PrimeFrattini
import Erdos1160.BinaryFourInvolutionCount
import Erdos1160.NormalPrime
import Erdos1160.OrderOneHundredSixtySharp
import Erdos1160.OrderThirtySharp
import Erdos1160.OrderThirtyTwoRootMerge

/-!
# Sharper solvable counts for groups of order 480
-/

@[expose] public section

namespace Erdos1160

private theorem card_square_one_mulAut_elementary_sixteen_le_331 :
    Nat.card {a : MulAut Kernel // a ^ 2 = 1} ≤ 331 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let V := Fin 4 → ZMod 2
  let : Finite (V ≃ₗ[ZMod 2] V) := Finite.of_injective
    (fun e : V ≃ₗ[ZMod 2] V => (e : V → V)) DFunLike.coe_injective
  let f := primeMulAutToLinearEquiv 2 4
  let encode (a : {a : MulAut Kernel // a ^ 2 = 1}) :
      {e : V ≃ₗ[ZMod 2] V // Function.Involutive e} :=
    ⟨f a.val, fun x => by
      have h : (f a.val) ^ 2 = 1 :=
        (map_pow f a.val 2).symm.trans ((congrArg f a.property).trans (map_one f))
      rw [pow_two] at h
      exact DFunLike.congr_fun h x⟩
  have hinj : Function.Injective encode := by
    intro a b h
    exact Subtype.ext (primeMulAutToLinearEquiv_injective 2 4 (congrArg Subtype.val h))
  exact (Nat.card_le_card_of_injective encode hinj).trans
    (card_binary_four_involutions_le (by simp [V]))

/-- At most 953,280 classes of order 480 have a normal elementary abelian subgroup
of order sixteen. -/
theorem order_four_hundred_eighty_elementary_sixteen_le_953280 :
    gWith HasNormalElementarySixteen 480 ≤ 953280 := by
  have he := gWith_by_kernel_le
    (fun Q E => Nonempty (GroupExtension Kernel E Q)) 30 480 (45 * 331 * 16)
    (by
      rintro Q Q' E e ⟨S⟩
      exact ⟨changeQuotient e.symm S⟩)
    (fun Q hQ => gWith_elementary_sixteen_extensions_of_card_thirty_le Q hQ
      card_square_one_mulAut_elementary_sixteen_le_331)
  have hcover : classesWith HasNormalElementarySixteen 480 ⊆
      classesWith (fun E => ∃ Q : FiniteGrp.{0}, Nat.card Q = 30 ∧
        Nonempty (GroupExtension Kernel E Q)) 480 := by
    rintro _ ⟨E, ⟨hE, N, hNnormal, ⟨e⟩⟩, rfl⟩
    let : N.Normal := hNnormal
    have hN : Nat.card N = 16 := (Nat.card_congr e.toEquiv).trans card_kernel
    let Q := FiniteGrp.of (E ⧸ N)
    have hQ : Nat.card Q = 30 := by
      change Nat.card (E ⧸ N) = 30
      rw [← N.index_eq_card, N.index_eq_card_div, hE, hN]
    exact ⟨E, ⟨hE, Q, hQ, ⟨changeKernel e.symm (extensionOfQuotient N (MulEquiv.refl _))⟩⟩, rfl⟩
  exact ((Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans he).trans
    (Nat.mul_le_mul_right _ g_thirty_le_four)

/-- At most 1,047,827 solvable groups of order 480 exist up to isomorphism. -/
theorem solvable_four_hundred_eighty_classes_le_1047827 :
    gWith (fun G => Group.IsSolvable G) 480 ≤ 1047827 := by
  let X₃ := classesWith (HasNormalPrime 3) 480
  let X₅ := classesWith (HasNormalPrime 5) 480
  let X₂ := classesWith HasNormalSylowTwo 480
  let X₁₆ := classesWith HasNormalElementarySixteen 480
  have hcover : classesWith (fun G => Group.IsSolvable G) 480 ⊆
      X₃ ∪ (X₅ ∪ (X₂ ∪ X₁₆)) := by
    rintro _ ⟨G, ⟨hG, hsolv⟩, rfl⟩
    let : Group.IsSolvable G := hsolv
    rcases solvable_order_four_hundred_eighty_cover G hG with h | h | h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩))
  have hfin : (X₃ ∪ (X₅ ∪ (X₂ ∪ X₁₆))).Finite :=
    (classesWith_finite _ _).union ((classesWith_finite _ _).union
      ((classesWith_finite _ _).union (classesWith_finite _ _)))
  have h₃ : X₃.ncard ≤ 60608 := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact (normal_prime_classes_le_of_actions_le 3 160 32 (by decide)
      card_actions_on_three_of_card_one_hundred_sixty_le).trans
      (Nat.mul_le_mul_left 32 g_one_hundred_sixty_le_1894)
  have h₅ : X₅.ncard ≤ 29664 := by
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    exact (normal_prime_classes_le 5 96 (by decide)).trans
      (Nat.mul_le_mul_left 96 g_ninety_six_le_three_hundred_nine)
  have h₂ : X₂.ncard ≤ 4275 := normal_sylow_two_four_hundred_eighty_classes_le
  have h₁₆ : X₁₆.ncard ≤ 953280 := order_four_hundred_eighty_elementary_sixteen_le_953280
  calc
    _ ≤ (X₃ ∪ (X₅ ∪ (X₂ ∪ X₁₆))).ncard := Set.ncard_le_ncard hcover hfin
    _ ≤ X₃.ncard + (X₅.ncard + (X₂.ncard + X₁₆.ncard)) :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add_left
        ((Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _)) _)
    _ ≤ _ := Nat.add_le_add h₃ (Nat.add_le_add h₅ (Nat.add_le_add h₂ h₁₆))

/-- At most 1,187,091 isomorphism classes of order 480 exist. -/
theorem g_four_hundred_eighty_le_1187091 : g 480 ≤ 1187091 := by
  rw [g_eq_solvable_add_nonsolvable]
  exact Nat.add_le_add solvable_four_hundred_eighty_classes_le_1047827
    gWith_order_four_hundred_eighty_nonsolvable_le

end Erdos1160

/--
info: 'Erdos1160.g_four_hundred_eighty_le_1187091' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_four_hundred_eighty_le_1187091
