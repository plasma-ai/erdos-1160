module

public import Erdos1160.Order1536RankSixNonabelianFrattini
public import Erdos1160.RankFiveNonabelianBudget
import all Erdos1160.Order1536RankSixNonabelianFrattini
import all Erdos1160.RankFiveNonabelianFrattiniCount
import Erdos1160.BinaryActionFour
import Erdos1160.ElementaryExtensionCenterBound
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.RankSevenFrattiniAction

/-!
# Nonabelian Frattini kernels at rank six and order 1024

The checked order-sixteen models and their elementary outer image charts
apply to the six-dimensional quotient. Each chart contributes one central
fibre for each of the six squares and fifteen swaps.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup Finset

namespace Erdos1160

private def MarkedRankSixOuterExtension {N : Type} [Group N] (a : Fin 6 → MulAut N)
    (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N P BinarySix) (x : Fin 6 → P),
    (∀ i, S.rightHom (x i) = binarySixVector i) ∧ ∀ i, S.conjAct (x i) = a i

private theorem marked_rank_six_outer_extension_classes_le {N : Type} [Group N] [Finite N]
    (a : Fin 6 → MulAut N) :
    gWith (MarkedRankSixOuterExtension a) 1024 ≤ Nat.card (center N) ^ 21 := by
  have h := gWith_elementary_extension_chart_center_le (MarkedRankSixOuterExtension a) 1024 a (by
    rintro P _ ⟨S, x, hx, hact⟩
    exact ⟨S, x, elementaryExtensionWord_bijective_of_binary_lifts S x hx, hact,
      fun i => binarySix_square (S.rightHom (x i)), fun _ _ => mul_comm _ _⟩)
  rw [Fintype.card_fin, card_rank_six_swap_positions] at h
  exact h

private def paddedBinarySixVector (r : ℕ) (i : Fin 6) : Multiplicative (Fin r → ZMod 2) :=
  if hi : i.val < r then Multiplicative.ofAdd (Pi.single ⟨i.val, hi⟩ 1) else 1

private theorem binary_six_extension_classes_le_of_outer_image_cover {N : Type} [Group N] [Finite N]
    {k : ℕ} (F : Fin k → Subgroup (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range))
    (hF : ∀ H : Subgroup (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range),
      (∀ a : H, a ^ 2 = 1) → ∃ i, H = F i ∧ Nat.card H ≤ 8) :
    gWith (fun P => Nonempty (GroupExtension N P (Multiplicative (Fin 6 → ZMod 2)))) 1024 ≤
      k * Nat.card (center N) ^ 21 := by
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let π := QuotientGroup.mk' (innerRange N)
  let I := {i : Fin k // (∀ a : F i, a ^ 2 = 1) ∧ Nat.card (F i) ≤ 8}
  let : Fintype I := Fintype.ofFinite I
  choose r hq using fun i : I => Higman.finite_mulEquiv_binary_of_sq_eq_one i.property.1
  let q (i : I) : F i.1 ≃* Multiplicative (Fin (r i) → ZMod 2) := (hq i).some
  choose α hα using fun (i : I) (j : Fin 6) => QuotientGroup.mk'_surjective (innerRange N)
    (((q i).symm (paddedBinarySixVector (r i) j)) : MulAut N ⧸ innerRange N)
  have hchart : ∀ P : FiniteGrp.{0}, Nat.card P = 1024 →
      Nonempty (GroupExtension N P BinarySix) → ∃ i : I, MarkedRankSixOuterExtension (α i) P := by
    rintro P _ ⟨S⟩
    obtain ⟨φ, hφ⟩ := exists_extension_outer_action S
    have hsq (a : φ.range) : a ^ 2 = 1 := by
      obtain ⟨x, rfl⟩ := φ.rangeRestrict_surjective a
      rw [← map_pow, binarySix_square, map_one]
    obtain ⟨i, hi, hcard⟩ := hF φ.range hsq
    let p : I := ⟨i, hi ▸ hsq, hi ▸ hcard⟩
    let u := (MulEquiv.subgroupCongr hi).trans (q p)
    obtain ⟨hlen, e, he⟩ := exists_binary_action_coordinates φ u
    have hcoord (j : Fin 6) : φ (e (binarySixVector j)) =
        ((q p).symm (paddedBinarySixVector (r p) j) : MulAut N ⧸ innerRange N) := by
      have hw : u (φ.rangeRestrict (e (binarySixVector j))) = paddedBinarySixVector (r p) j := by
        apply Multiplicative.toAdd.injective
        funext a
        change (u (φ.rangeRestrict (e (Multiplicative.ofAdd (Pi.single j 1))))).toAdd a = _
        rw [he]
        unfold paddedBinarySixVector
        split
        · change (Pi.single j (1 : ZMod 2) : Fin 6 → ZMod 2) (Fin.castLE hlen a) =
            (Pi.single _ (1 : ZMod 2) : Fin (r p) → ZMod 2) a
          simp [Pi.single_apply, Fin.ext_iff]
        · change (Pi.single j (1 : ZMod 2) : Fin 6 → ZMod 2) (Fin.castLE hlen a) = 0
          apply Pi.single_eq_of_ne
          intro h
          have ha := congrArg Fin.val h
          change a.val = j.val at ha
          omega
      have h := congrArg (fun w => (((q p).symm w) : MulAut N ⧸ innerRange N)) hw
      change (((q p).symm (q p ((MulEquiv.subgroupCongr hi)
        (φ.rangeRestrict (e (binarySixVector j)))))) : MulAut N ⧸ innerRange N) = _ at h
      rw [(q p).symm_apply_apply] at h
      exact h
    choose y hy using fun j => S.rightHom_surjective (e (binarySixVector j))
    have hmark (j : Fin 6) : π (α p j) = π (S.conjAct (y j)) := by
      rw [hα, ← hφ, hy, hcoord]
    choose x hx hact using fun j => exists_lift_with_outer_action S (y j) _ (hmark j)
    let T := remarkExtensionQuotient S e.symm
    refine ⟨p, T, x, fun j => ?_, fun j => ?_⟩
    · change e.symm (S.rightHom (x j)) = binarySixVector j
      rw [hx, hy, e.symm_apply_apply]
    · rw [remarkExtensionQuotient_conjAct]
      exact hact j
  have hcount : Fintype.card I ≤ k :=
    (Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective).trans_eq
      (Fintype.card_fin k)
  calc
    _ ≤ ∑ i : I, gWith (MarkedRankSixOuterExtension (α i)) 1024 :=
      Higman.gWith_le_sum_of_order_cover _ hchart
    _ ≤ ∑ _ : I, Nat.card (center N) ^ 21 :=
      Finset.sum_le_sum fun i _ => marked_rank_six_outer_extension_classes_le (α i)
    _ = Fintype.card I * Nat.card (center N) ^ 21 := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcount

private theorem rank_six_model_extensions_le_of_sorted_outer_certificate (i : Fin 9)
    [OrderSixteenOuterData.SortedOuterCertificate i] :
    gWith (fun P => Nonempty (GroupExtension (OrderSixteenNonabelianModel i) P
      (Multiplicative (Fin 6 → ZMod 2)))) 1024 ≤
      orderSixteenElementaryOuterCount i * orderSixteenNonabelianCenterCount i ^ 21 := by
  let N := OrderSixteenNonabelianModel i
  let : Finite (MulAut N) :=
    Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let F (p : OrderSixteenOuterData.Chart i) : Subgroup (OrderSixteenOuterData.Outer i) :=
    closure (Set.range (fun j => OrderSixteenOuterData.outerQuotient i
      (OrderSixteenOuterData.chartRep i p j)))
  have hF (H : Subgroup (OrderSixteenOuterData.Outer i)) (hsq : ∀ a : H, a ^ 2 = 1) :
      ∃ p, H = F p ∧ Nat.card H ≤ 8 := by
    have hsize := OrderSixteenOuterData.card_elementary_outer_le i H hsq
    obtain ⟨v, hv, hc, hH⟩ := exists_closure_fin_three_of_elementary_card_le_eight H hsq hsize
    obtain ⟨p, hp⟩ := OrderSixteenOuterData.outer_triple_chart_cover i v hv hc
    exact ⟨p, hH.symm.trans hp, hsize⟩
  have hcount := binary_six_extension_classes_le_of_outer_image_cover F hF
  rw [card_center_orderSixteenNonabelianModel i] at hcount
  exact hcount

private theorem order1024_rank_six_nonabelian_frattini_classes_le_of_kernel_models
    {I : Type} [Fintype I] (N : I → Type) [∀ i, Group (N i)] (B : I → ℕ)
    (hmodels : ∀ (K : Type) [Group K] [Finite K], Nat.card K = 16 → ¬ IsMulCommutative K →
      ∃ i, Nonempty (K ≃* N i))
    (hcount : ∀ i, gWith (fun P => Nonempty (GroupExtension (N i) P
      (Multiplicative (Fin 6 → ZMod 2)))) 1024 ≤ B i) :
    gWith RankSixNonabelianFrattini 1024 ≤ ∑ i : I, B i := by
  let F (i : I) (P : FiniteGrp.{0}) : Prop := Nonempty (GroupExtension (N i) P BinarySix)
  have hcover : ∀ P : FiniteGrp.{0}, Nat.card P = 1024 → RankSixNonabelianFrattini P →
      ∃ j, F j P := by
    rintro P hP ⟨hr, hnc⟩
    have hp : IsPGroup 2 P := IsPGroup.of_card (n := 10) hP
    have hN : Nat.card (frattini P) = 16 := by
      have h := (frattini P).card_mul_index
      rw [index_eq_card, card_frattini_quotient_two_pow_rank hp, hr, hP] at h
      omega
    obtain ⟨e⟩ := frattini_binary_coordinates hp
    let e' : (P ⧸ frattini P) ≃* BinarySix := by
      change (P ⧸ frattini P) ≃* Multiplicative (Fin 6 → ZMod 2)
      rw [← hr]
      exact e
    obtain ⟨j, ⟨u⟩⟩ := hmodels (frattini P) hN hnc
    exact ⟨j, ⟨changeKernel u.symm (extensionOfQuotient (frattini P) e')⟩⟩
  exact (Higman.gWith_le_sum_of_order_cover F hcover).trans (Finset.sum_le_sum fun j _ => hcount j)

/-- There are at most 474,989,048,365,056 rank-six groups of order 1024 with
nonabelian Frattini subgroup. -/
theorem order1024_rank_six_nonabelian_frattini_classes_le :
    gWith RankSixNonabelianFrattini 1024 ≤ 474989048365056 := by
  have h := order1024_rank_six_nonabelian_frattini_classes_le_of_kernel_models
    OrderSixteenNonabelianModel (fun i =>
      orderSixteenElementaryOuterCount i * orderSixteenNonabelianCenterCount i ^ 21)
    order_sixteen_nonabelian_models (fun i => by
      fin_cases i
      · exact rank_six_model_extensions_le_of_sorted_outer_certificate 0
      · exact rank_six_model_extensions_le_of_sorted_outer_certificate 1
      · exact rank_six_model_extensions_le_of_sorted_outer_certificate 2
      · exact rank_six_model_extensions_le_of_sorted_outer_certificate 3
      · exact rank_six_model_extensions_le_of_sorted_outer_certificate 4
      · exact rank_six_model_extensions_le_of_sorted_outer_certificate 5
      · exact rank_six_model_extensions_le_of_sorted_outer_certificate 6
      · exact rank_six_model_extensions_le_of_sorted_outer_certificate 7
      · exact rank_six_model_extensions_le_of_sorted_outer_certificate 8)
  exact h.trans_eq (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.order1024_rank_six_nonabelian_frattini_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1024_rank_six_nonabelian_frattini_classes_le
