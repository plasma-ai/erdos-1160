module

public import Erdos1160.OrderTwoHundredFortyThree
public import Erdos1160.OrderEightyOneClassThreeFour
public import Erdos1160.CentralPresentationInversionCount
import all Erdos1160.OrderTwoHundredFortyThreeRankThreeRelators
import all Erdos1160.OrderEightyOneShortClassTwo
import all Erdos1160.OrderTwoHundredFortyThreeNonabelian
import Erdos1160.OrderEightyOneMixedNormal
import Erdos1160.ClassThreeLastRelator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Erdos1160.OrderTwoHundredFortyThreeAbelianSignedCount

/-!
# Counting central extensions over the normalized order-81 quotients
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem fixed_centralKernelThree : ∀ a : CentralKernelThree, a = a⁻¹ → a = 1 := by
  change ∀ a : ZMod 3, a = -a → a = 0
  decide +kernel

private theorem gWith_order243_of_inverse_presentations {I α J : Type} [Fintype I] [Finite J]
    (r : I → J → FreeGroup α) (P : FiniteGrp.{0} → Prop)
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 243 → P G →
      ∃ i, HasCentralExtension CentralKernelThree (PresentedGroup (Set.range (r i))) G) :
    gWith P 243 ≤ Fintype.card I * ((3 ^ Nat.card J + 1) / 2) := by
  have hcard : Nat.card CentralKernelThree = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let Q (i : I) := PresentedGroup (Set.range (r i))
  let QP (i : I) := HasCentralExtension CentralKernelThree (Q i)
  calc
    _ ≤ ∑ i, gWith (QP i) 243 := gWith_le_sum_of_cover P QP 243 hcover
    _ ≤ ∑ _ : I, (3 ^ Nat.card J + 1) / 2 := by
      apply Finset.sum_le_sum
      intro i _
      let q := PresentedGroup.mk (Set.range (r i))
      have hker : q.ker = Subgroup.normalClosure (Set.range (r i)) := QuotientGroup.ker_mk' _
      have h := twice_gWith_central_presentation_le 243 q (PresentedGroup.mk_surjective _)
        (r i) hker ⊤ fixed_centralKernelThree (QP i) (by
          intro E _ hE
          obtain ⟨S, hS⟩ := hE
          exact ⟨S, S.freeLift q, S.rightHom_comp_freeLift q, hS, Subgroup.mem_top _⟩)
      rw [Subgroup.card_top, Nat.card_fun, hcard] at h
      omega
    _ = _ := by simp

private def mixedRelators (i : Fin 3) : Fin 4 → FreeGroup (Fin 2) :=
  ![order81MixedClassTwoRelator 0 0, order81MixedClassTwoRelator 1 0,
    order81MixedClassTwoRelator 0 1] i

private def classThreeRelators (i : Fin 4) : Fin 5 → FreeGroup (Fin 2) :=
  let j := orderEightyOneClassThreeFourParameters i
  orderEightyOneClassThreeRelators (Fin.castLE (by decide) j.1, j.2, 0)

private theorem class_two_count : gWith Order243HasClassTwoQuotient 243 ≤ 1704 := by
  let P₁ (G : FiniteGrp.{0}) := ∃ i, HasCentralExtension CentralKernelThree
    (PresentedGroup (Set.range (mixedRelators i))) G
  let P₂ (G : FiniteGrp.{0}) := ∃ i, HasCentralExtension CentralKernelThree
    (PresentedGroup (Set.range (order243RankThreeRelator i))) G
  have hcover (G : FiniteGrp.{0}) (h : Order243HasClassTwoQuotient G) : P₁ G ∨ P₂ G := by
    obtain ⟨Q, hQ, hnc, hc, hExt⟩ := h
    rcases order_eighty_one_class_two_normalized_chart_exists hQ hnc hc with
      ⟨a, b, h⟩ | ⟨a, b, c, e, f, h⟩
    · left
      rcases order81_mixed_chart_normalize h with h | h | h
      · obtain ⟨u⟩ := order81_mixed_class_two_presented hQ h
        exact ⟨0, hExt.changeQuotient u⟩
      · obtain ⟨u⟩ := order81_mixed_class_two_presented hQ h
        exact ⟨1, hExt.changeQuotient u⟩
      · obtain ⟨u⟩ := order81_mixed_class_two_presented hQ h
        exact ⟨2, hExt.changeQuotient u⟩
    · right
      rcases order81_rank_three_chart_normalize h with h | h | h
      · obtain ⟨u⟩ := order81_rank_three_class_two_presented hQ h
        exact ⟨0, hExt.changeQuotient u⟩
      · obtain ⟨u⟩ := order81_rank_three_class_two_presented hQ h
        exact ⟨1, hExt.changeQuotient u⟩
      · obtain ⟨u⟩ := order81_rank_three_class_two_presented hQ h
        exact ⟨2, hExt.changeQuotient u⟩
  have h₁ : gWith P₁ 243 ≤ 123 := by
    simpa [Nat.card_fin] using gWith_order243_of_inverse_presentations mixedRelators P₁ (fun _ _ h => h)
  have h₂ : gWith P₂ 243 ≤ 1581 := gWith_order243_rank_three_relators_le P₂ (fun _ _ h => h)
  let C (b : Bool) := if b then P₁ else P₂
  have hsum := gWith_le_sum_of_cover Order243HasClassTwoQuotient C 243 (by
    intro G _ h
    rcases hcover G h with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩)
  simp [C] at hsum
  omega

private def classThreeAdmissible : Subgroup (Fin 5 → CentralKernelThree) :=
  (Pi.evalMonoidHom (fun _ : Fin 5 => CentralKernelThree) 4).ker

private theorem card_classThreeAdmissible_le : Nat.card classThreeAdmissible ≤ 81 := by
  let f (a : classThreeAdmissible) (i : Fin 4) := a.val i.castSucc
  have h (a : classThreeAdmissible) : a.val 4 = 1 := a.property
  have hf : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    funext j
    fin_cases j
    · exact congrFun he (0 : Fin 4)
    · exact congrFun he (1 : Fin 4)
    · exact congrFun he (2 : Fin 4)
    · exact congrFun he (3 : Fin 4)
    · exact (h a).trans (h b).symm
  have hcard : Nat.card CentralKernelThree = 3 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact (Nat.card_le_card_of_injective f hf).trans_eq (by rw [Nat.card_fun, Nat.card_fin, hcard]; decide)

private theorem class_three_code_mem {E : Type} [Group E] (i : Fin 4)
    (S : GroupExtension CentralKernelThree E (PresentedGroup (Set.range (classThreeRelators i))))
    (q : FreeGroup (Fin 2) →* PresentedGroup (Set.range (classThreeRelators i)))
    (hr : q.ker = Subgroup.normalClosure (Set.range (classThreeRelators i)))
    (u : FreeGroup (Fin 2) →* E) (hu : S.rightHom.comp u = q)
    (hcent : ∀ a e, Commute (S.inl a) e) :
    S.centralRelatorCode (classThreeRelators i) hr u hu ∈ classThreeAdmissible := by
  let x := u (FreeGroup.of 0)
  let y := u (FreeGroup.of 1)
  let z := (x * y)⁻¹ * (y * x)
  let w := (x * z)⁻¹ * (z * x)
  let a := S.centralRelatorCode (classThreeRelators i) hr u hu
  have hval (j : Fin 5) : S.inl (a j) = u (classThreeRelators i j) :=
    S.inl_centralRelatorCode _ hr u hu j
  have hyx : y * x = x * y * z := by dsimp only [z]; group
  have hzx : z * x = x * z * w := by dsimp only [w]; group
  have h₂ : u (classThreeRelators i 2) = (z * y) * (y * z)⁻¹ := by
    simp [classThreeRelators, orderEightyOneClassThreeRelators, x, y, z, mul_inv_rev, mul_assoc]
  have h₃ : u (classThreeRelators i 3) = (w * x) * (x * w)⁻¹ := by
    simp [classThreeRelators, orderEightyOneClassThreeRelators, x, y, z, w, mul_inv_rev, mul_assoc]
  have h₄ : u (classThreeRelators i 4) = (w * y) * (y * w)⁻¹ := by
    simp [classThreeRelators, orderEightyOneClassThreeRelators, x, y, z, w, mul_inv_rev, mul_assoc]
  have hcentral (j : Fin 5) : S.inl (a j) ∈ Subgroup.center E :=
    Subgroup.mem_center_iff.mpr fun e => (hcent (a j) e).symm.eq
  have hcomm := classThreeLastRelator x y z w hyx hzx
    ((hval 2).trans h₂ ▸ hcentral 2)
    ((hval 3).trans h₃ ▸ hcentral 3)
    ((hval 4).trans h₄ ▸ hcentral 4)
  change a 4 = 1
  apply S.inl_injective
  rw [hval, h₄, map_one, hcomm, mul_inv_cancel]

private theorem class_three_count : gWith Order243HasClassThreeQuotient 243 ≤ 164 := by
  let Q (i : Fin 4) := PresentedGroup (Set.range (classThreeRelators i))
  let QP (i : Fin 4) := HasCentralExtension CentralKernelThree (Q i)
  calc
    _ ≤ ∑ i, gWith (QP i) 243 := by
      apply gWith_le_sum_of_cover
      intro G _ h
      obtain ⟨P, hP, hc, hExt⟩ := h
      obtain ⟨i, ⟨e⟩⟩ := exists_orderEightyOne_classThree_four_model hP hc
      exact ⟨i, hExt.changeQuotient e⟩
    _ ≤ ∑ _ : Fin 4, 41 := by
      apply Finset.sum_le_sum
      intro i _
      let q := PresentedGroup.mk (Set.range (classThreeRelators i))
      have hker : q.ker = Subgroup.normalClosure (Set.range (classThreeRelators i)) := QuotientGroup.ker_mk' _
      have h := twice_gWith_central_presentation_le 243 q (PresentedGroup.mk_surjective _)
        (classThreeRelators i) hker classThreeAdmissible fixed_centralKernelThree (QP i) (by
          intro E _ hE
          obtain ⟨S, hc⟩ := hE
          exact ⟨S, S.freeLift q, S.rightHom_comp_freeLift q, hc, class_three_code_mem i S q hker _ _ hc⟩)
      have hcard := card_classThreeAdmissible_le
      omega
    _ = 164 := by decide

/-- Inverting the kernel marking and constraining the rank-three relators leaves
at most 2,310 isomorphism classes of groups of order 243. -/
theorem g_order243_le_2310 : g 243 ≤ 2310 := by
  let A (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 81 ∧ IsAbelian Q ∧
    HasCentralExtension CentralKernelThree Q G
  let P (i : Fin 3) : FiniteGrp.{0} → Prop :=
    ![A, Order243HasClassTwoQuotient, Order243HasClassThreeQuotient] i
  have hcover (G : FiniteGrp.{0}) (hG : Nat.card G = 243) : ∃ i, P i G := by
    obtain ⟨Q, hQ, hExt⟩ := exists_central_extension_order243 G hG
    by_cases ha : IsAbelian Q
    · exact ⟨0, Q, hQ, ha, hExt⟩
    by_cases hc : commutator Q ≤ Subgroup.center Q
    · exact ⟨1, Q, hQ, fun h => ha h.is_comm.comm, hc, hExt⟩
    · exact ⟨2, Q, hQ, hc, hExt⟩
  have hle := g_order243_le_sum_of_cover P hcover
  have ha : gWith A 243 ≤ 442 := gWith_order243_abelian_central_quotient_le_442
  have h₂ := class_two_count
  have h₃ := class_three_count
  rw [Fin.sum_univ_three] at hle
  change g 243 ≤ gWith A 243 + gWith Order243HasClassTwoQuotient 243 +
    gWith Order243HasClassThreeQuotient 243 at hle
  omega

/-- A weaker form of the order-243 count for the four-order budget. -/
theorem g_order243_le_2634 : g 243 ≤ 2634 := g_order243_le_2310.trans (by decide)

end Erdos1160

/-- info: 'Erdos1160.g_order243_le_2310' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order243_le_2310
