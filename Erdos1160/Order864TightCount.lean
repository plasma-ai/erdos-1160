module

public import Erdos1160.Order864NormalThreeSharp
public import Erdos1160.Order864PlaneSharp

import Erdos1160.Order864NormalOdd
import all Erdos1160.Order864PlaneCount
import Erdos1160.OrderNinetySixComparison
import all Erdos1160.OrderFourHundredThirtyTwo
import all Erdos1160.OrderFourHundredThirtyTwoNormalNine
import all Erdos1160.RestrictedQuotientExtensionCount

/-!
# A sharper group count at order 864
-/

@[expose] public section

open CategoryTheory Finset

namespace Erdos1160

private theorem gWith_ninety_six_nonnormal_three_le :
    gWith (fun Q => ¬ HasNormalThree Q) 96 ≤ 158 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let A := classesWith (fun Q => HasNormalSylowTwo Q ∧ ¬ HasNormalThree Q) 96
  let B := classesWith (ExtensionOfKernelOrder 4 (Equiv.Perm (Fin 4))) 96
  let C := classesWith (fun Q => ¬ HasNormalSylowTwo Q ∧ Nat.card (Sylow 3 Q) = 16) 96
  have hcover : classesWith (fun Q => ¬ HasNormalThree Q) 96 ⊆ (A ∪ B) ∪ C := by
    rintro _ ⟨Q, ⟨hQ, h3⟩, rfl⟩
    by_cases h2 : HasNormalSylowTwo Q
    · exact Or.inl (Or.inl ⟨Q, ⟨hQ, h2, h3⟩, rfl⟩)
    · let P : Sylow 3 Q := default
      let T : Sylow 2 Q := default
      have hPcard : Nat.card P = 3 :=
        (sylow_card_index_of_card_eq_two_pow_mul_prime P (a := 5) (by decide) hQ).1
      have hP : ¬ (P : Subgroup Q).Normal := fun hn => h3 ⟨P, hn, hPcard⟩
      have hT : ¬ (T : Subgroup Q).Normal := fun hn => h2 ⟨T, hn⟩
      rcases order_ninety_six_of_nonnormal_sylows hQ P T hP hT with h | ⟨f, hf, hk⟩
      · exact Or.inr ⟨Q, ⟨hQ, h2, h⟩, rfl⟩
      · have he := extensionOfKernelOrder_of_quotient f.ker (QuotientGroup.quotientKerEquivOfSurjective f hf)
        rw [hk] at he
        exact Or.inl (Or.inr ⟨Q, ⟨hQ, he⟩, rfl⟩)
  have hfin : ((A ∪ B) ∪ C).Finite :=
    ((classesWith_finite _ _).union (classesWith_finite _ _)).union (classesWith_finite _ _)
  have hA : A.ncard ≤ 116 := by
    have h := normal_sylow_two_nonnormal_three_ninety_six_classes_le
    have h32 := g_thirty_two_le_ninety_five
    have hh := g_thirty_two_rank_ge_four_le_seven
    change gWith (fun Q => HasNormalSylowTwo Q ∧ ¬ HasNormalThree Q) 96 ≤ _
    omega
  have hB : B.ncard ≤ 40 := gWith_symmetric_four_kernel_four_le_forty
  have hC : C.ncard ≤ 2 := gWith_order_ninety_six_sixteen_sylow_three_le_two
  calc
    _ ≤ ((A ∪ B) ∪ C).ncard := Set.ncard_le_ncard hcover hfin
    _ ≤ A.ncard + B.ncard + C.ncard :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    _ ≤ 158 := Nat.add_le_add (Nat.add_le_add hA hB) hC

private def PlaneExtensionsOver (A : FiniteGrp.{0} → Prop) (E : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 96 ∧ A Q ∧ ¬ HasNormalThree E ∧
    Nonempty (GroupExtension Plane E Q)

private theorem gWith_plane_extensions_over_le (A : FiniteGrp.{0} → Prop) (B : ℕ)
    (hB : ∀ Q : FiniteGrp.{0}, Nat.card Q = 96 → A Q →
      gWith (fun E => ¬ HasNormalThree E ∧ Nonempty (GroupExtension Plane E Q)) 864 ≤ B) :
    gWith (PlaneExtensionsOver A) 864 ≤ gWith A 96 * B := by
  classical
  let QClass := classesWith A 96
  let X := classesWith (PlaneExtensionsOver A) 864
  have hrep (x : QClass) : ∃ Q : FiniteGrp.{0}, Nat.card Q = 96 ∧ A Q ∧ cls Q = x.val := by
    obtain ⟨Q, hQ, hcls⟩ := x.property
    exact ⟨Q, hQ.1, hQ.2, hcls⟩
  choose Q hQ hA hcls using hrep
  let Y (x : QClass) :=
    classesWith (fun E => ¬ HasNormalThree E ∧ Nonempty (GroupExtension Plane E (Q x))) 864
  have hcover (y : X) : ∃ x : QClass, y.val ∈ Y x := by
    obtain ⟨E, ⟨hE, Q₀, hQ₀, hA₀, hno, ⟨S⟩⟩, hclsE⟩ := y.property
    let x : QClass := ⟨cls Q₀, ⟨Q₀, ⟨hQ₀, hA₀⟩, rfl⟩⟩
    obtain ⟨e⟩ := (cls_eq_iff _ _).mp (hcls x).symm
    exact ⟨x, E, ⟨hE, hno, ⟨changeQuotient e S⟩⟩, hclsE⟩
  let encode (y : X) : Σ x : QClass, Y x := ⟨(hcover y).choose, y.val, (hcover y).choose_spec⟩
  have hi : Function.Injective encode := fun _ _ h =>
    Subtype.ext (congrArg (fun w : Σ x : QClass, Y x => w.2.val) h)
  let : Finite QClass := classesWith_finite A 96
  let : Fintype QClass := Fintype.ofFinite QClass
  let : ∀ x : QClass, Finite (Y x) := fun _ => classesWith_finite _ _
  have hY (x : QClass) : Nat.card (Y x) ≤ B := hB (Q x) (hQ x) (hA x)
  calc
    Nat.card X ≤ Nat.card (Σ x : QClass, Y x) := Nat.card_le_card_of_injective encode hi
    _ = ∑ x : QClass, Nat.card (Y x) := Nat.card_sigma
    _ ≤ ∑ _x : QClass, B := sum_le_sum fun x _ => hY x
    _ = gWith A 96 * B := by
      rw [sum_const, Nat.nsmul_eq_mul, card_univ, Fintype.card_eq_nat_card]
      rfl

/-- Without a normal subgroup of order three, groups with a normal elementary
abelian subgroup of order nine contribute at most 48,803,840 classes at order 864. -/
theorem gWith_order864_normal_plane_without_three_le :
    gWith (fun E => ¬ HasNormalThree E ∧ HasNormalElementaryNine E) 864 ≤ 48803840 := by
  let A := classesWith (PlaneExtensionsOver HasNormalThree) 864
  let B := classesWith (PlaneExtensionsOver (fun Q => ¬ HasNormalThree Q)) 864
  have hcover : classesWith (fun E => ¬ HasNormalThree E ∧ HasNormalElementaryNine E) 864 ⊆ A ∪ B := by
    rintro _ ⟨E, ⟨hE, h₃, N, hn, ⟨e⟩⟩, rfl⟩
    let : N.Normal := hn
    have hN : Nat.card N = 9 := (Nat.card_congr e.toEquiv).trans card_plane
    let Q := FiniteGrp.of (E ⧸ N)
    have hQ : Nat.card Q = 96 := by
      change Nat.card (E ⧸ N) = 96
      rw [← N.index_eq_card, N.index_eq_card_div, hE, hN]
    let S := changeKernel e.symm (extensionOfQuotient N (MulEquiv.refl _))
    by_cases h : HasNormalThree Q
    · exact Or.inl ⟨E, ⟨hE, Q, hQ, h, h₃, ⟨S⟩⟩, rfl⟩
    · exact Or.inr ⟨E, ⟨hE, Q, hQ, h, h₃, ⟨S⟩⟩, rfl⟩
  have hA : A.ncard ≤ 1560576 :=
    (gWith_plane_extensions_over_le HasNormalThree 4096 (fun Q hQ h =>
      gWith_order864_plane_irreducible_fixed_quotient_le Q hQ 0 (fun hn => (hn h).elim))).trans
      (Nat.mul_le_mul_right _ normal_three_ninety_six_classes_le)
  have hB : B.ncard ≤ 47243264 :=
    (gWith_plane_extensions_over_le (fun Q => ¬ HasNormalThree Q) 299008 (fun Q hQ _ =>
      gWith_order864_plane_irreducible_fixed_quotient_le Q hQ 294912 (fun _ => le_rfl))).trans
      (Nat.mul_le_mul_right _ gWith_ninety_six_nonnormal_three_le)
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add hA hB

/-- At most 96,252,704 isomorphism classes of groups have order 864. -/
theorem order864_le_96252704 : g 864 ≤ 96252704 := by
  let A := classesWith HasNormalThree 864
  let B := classesWith (fun E => ¬ HasNormalThree E ∧ HasNormalElementaryNine E) 864
  have hcover : cls '' {E : FiniteGrp.{0} | Nat.card E = 864} ⊆ A ∪ B := by
    rintro _ ⟨E, hE, rfl⟩
    by_cases h₃ : HasNormalThree E
    · exact Or.inl ⟨E, ⟨hE, h₃⟩, rfl⟩
    · obtain ⟨N, hn, hN⟩ := (order864_normal_three_or_nine E hE).resolve_left h₃
      let : N.Normal := hn
      have hcube := cube_eq_one_of_normal_order_nine N hN h₃
      exact Or.inr ⟨E, ⟨hE, h₃, N, hn, elementary_of_card_nine_and_cube_one hN hcube⟩, rfl⟩
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add gWith_order864_normal_three_le_47448864
      gWith_order864_normal_plane_without_three_le

end Erdos1160

/-- info: 'Erdos1160.order864_le_96252704' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order864_le_96252704
