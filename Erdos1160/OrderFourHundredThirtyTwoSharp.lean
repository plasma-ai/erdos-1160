module

public import Erdos1160.OrderFourHundredThirtyTwo
import Erdos1160.OrderFourHundredThirtyTwoInvariantThree
import all Erdos1160.OrderFourHundredThirtyTwo
import all Erdos1160.OrderFourHundredThirtyTwoNineActions
import all Erdos1160.OrderOneHundredFortyFourSharp
import all Erdos1160.OrderSixteenTernarySylowActions
import all Erdos1160.OrderFortyEightNormalTwo
import Erdos1160.OrderFourHundredThirtyTwoNineQuotient
import Erdos1160.OrderFourHundredThirtyTwoRelatorSign
import Erdos1160.OrderOneHundredFortyFourNormalThreeSharp
import Erdos1160.OrderOneHundredFortyFourNormalTwoSharp
import Erdos1160.PointwiseSix

/-!
# Sharper counts of the normal order-three and order-nine families at order 432
-/

@[expose] public section

open CategoryTheory
open scoped Pointwise

namespace Erdos1160

private theorem card_order_sixteen_ternary_plane_actions_le
    {P S : Type} [Group P] [Finite P] [Group S] (hP : Nat.card P = 16)
    (eS : S ≃* ternaryTwoSubgroup) :
    Nat.card (P →* S) ≤ 496 := by
  obtain ⟨i, ⟨eP⟩⟩ := order_thirty_two_parent_of_quotient P hP
  let e := (eP.monoidHomCongrLeftEquiv (N := S)).trans
    (eS.monoidHomCongrRightEquiv (M := OrderThirtyTwoQuotient i))
  have hbudget : ∀ j : Fin 14, orderSixteenTernaryPlaneBudget j ≤ 496 := by decide +kernel
  exact (Nat.card_congr e).trans_le ((card_hom_to_ternary_sylow i).trans (hbudget i))

private theorem fixed_complement_plane_splits_le_4464 (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 48) : gWith (HasSplitPresentation Plane Q) 432 ≤ 4464 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hSylow : ∃ S : Sylow 2 (MulAut Plane), Nonempty (S ≃* ternaryTwoSubgroup) :=
    exists_sylow_two_equiv_ternaryTwoSubgroup
  obtain ⟨S, ⟨eS⟩⟩ := hSylow
  let P : Sylow 2 Q := default
  let R : Sylow 3 Q := default
  have hP : Nat.card P = 16 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) (k := 3) hQ (by decide)).1
  have hR : Nat.card R = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 16) (by simpa using hQ) (by decide)).1
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := R) 3 (by rw [hR])
  have horder : orderOf (z : Q) = 3 := (Subgroup.orderOf_coe z).trans hz
  have hzp : Subgroup.zpowers (z : Q) = (R : Subgroup Q) := by
    apply Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr z.property)
    rw [Nat.card_zpowers, horder, hR]
  have hgen : Subgroup.closure ((P : Set Q) ∪ {(z : Q)}) = ⊤ := by
    rw [Subgroup.closure_union, ← Subgroup.zpowers_eq_closure, hzp]
    change Subgroup.closure ((P : Subgroup Q) : Set Q) ⊔ (R : Subgroup Q) = ⊤
    rw [Subgroup.closure_eq]
    apply Subgroup.eq_top_of_card_eq
    apply Nat.dvd_antisymm (Subgroup.card_subgroup_dvd_card _)
    rw [hQ]
    exact Nat.lcm_dvd (hP ▸ Subgroup.card_dvd_of_le le_sup_left)
      (hR ▸ Subgroup.card_dvd_of_le le_sup_right)
  let : Finite (MulAut Plane) :=
    Finite.of_injective (fun f : MulAut Plane => (f : Plane → Plane)) DFunLike.coe_injective
  let : Finite (Q →* MulAut Plane) :=
    Finite.of_injective (fun f : Q →* MulAut Plane => (f : Q → MulAut Plane)) DFunLike.coe_injective
  let : Finite (P →* S) :=
    Finite.of_injective (fun f : P →* S => (f : P → S)) DFunLike.coe_injective
  let A := {φ : Q →* MulAut Plane // ∀ x : P, φ x ∈ (S : Subgroup (MulAut Plane))}
  have hzpow : (z : Q) ^ 3 = 1 :=
    (congrArg (fun n : ℕ => (z : Q) ^ n) horder.symm).trans (pow_orderOf_eq_one _)
  let encode (φ : A) : (P →* S) × {a : MulAut Plane // a ^ 3 = 1} :=
    (((φ.val.comp (P : Subgroup Q).subtype).codRestrict _ φ.property),
      ⟨φ.val z, by rw [← map_pow, hzpow, map_one]⟩)
  have hi : Function.Injective encode := by
    intro φ ψ h
    apply Subtype.ext
    apply MonoidHom.eq_of_eqOn_dense hgen
    intro x hx
    rcases hx with hx | hx
    · exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Prod.fst h) (⟨x, hx⟩ : P))
    · obtain rfl := Set.mem_singleton_iff.mp hx
      exact congrArg (fun c => (c.2 : MulAut Plane)) h
  apply gWith_split_le_of_representatives Plane Q 432 4464
  refine ⟨A, inferInstance, Subtype.val, ?_, ?_⟩
  · calc
      _ ≤ Nat.card ((P →* S) × {a : MulAut Plane // a ^ 3 = 1}) :=
        Nat.card_le_card_of_injective encode hi
      _ = _ := Nat.card_prod _ _
      _ ≤ 4464 := Nat.mul_le_mul (card_order_sixteen_ternary_plane_actions_le hP eS) card_cube_one_plane_le
  · intro φ
    let θ := φ.comp (P : Subgroup Q).subtype
    have hθ : IsPGroup 2 θ.range := P.isPGroup'.of_surjective θ.rangeRestrict θ.rangeRestrict_surjective
    obtain ⟨T, hT⟩ := hθ.exists_le_sylow
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq (MulAut Plane) T S
    have hmap := congrArg (fun U : Sylow 2 (MulAut Plane) => (U : Subgroup (MulAut Plane))) ha
    rw [Sylow.coe_subgroup_smul] at hmap
    let χ := (MulAut.conj a).toMonoidHom.comp φ
    have hχ (x : P) : χ x ∈ (S : Subgroup (MulAut Plane)) := by
      rw [← hmap]
      exact Subgroup.mem_map.mpr ⟨θ x, hT ⟨x, rfl⟩, rfl⟩
    exact ⟨⟨χ, hχ⟩, ⟨SemidirectProduct.congr' (φ₁ := φ) a (MulEquiv.refl Q)⟩⟩

/-- At most 281232 groups of order 432 split over an elementary abelian
kernel of order nine, up to isomorphism. -/
theorem order_four_hundred_thirty_two_plane_splits_le_281232 :
    gWith (fun G => ∃ Q : FiniteGrp.{0}, Nat.card Q = 48 ∧
      HasSplitPresentation (FiniteGrp.of (Multiplicative (ZMod 3 × ZMod 3))) Q G) 432 ≤ 281232 := by
  refine (gWith_by_kernel_le (fun Q G => HasSplitPresentation Plane Q G) 48 432 4464 ?_
    fixed_complement_plane_splits_le_4464).trans (Nat.mul_le_mul_right _ g_forty_eight_le_sixty_three)
  rintro Q Q' G e ⟨φ, ⟨f⟩⟩
  exact ⟨_, ⟨f.trans (SemidirectProduct.congr' (MulEquiv.refl Plane) e.symm)⟩⟩

/-- At most 387940 groups of order 432 have a normal subgroup of order three, up to isomorphism. -/
theorem normal_three_four_hundred_thirty_two_classes_le_387940 :
    gWith HasNormalThree 432 ≤ 387940 := by
  let Nine (Q : FiniteGrp.{0}) := ∃ P : Subgroup Q, P.Normal ∧ Nat.card P = 9
  let ThreeOnly (Q : FiniteGrp.{0}) := HasNormalThree Q ∧ ¬ Nine Q
  let Y (P : FiniteGrp.{0} → Prop) (E : FiniteGrp.{0}) :=
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 144 ∧ P Q ∧ ExtensionOfKernelOrder 3 Q E
  let A := classesWith (Y HasNormalSylowTwo) 432
  let B := classesWith (Y ThreeOnly) 432
  let C := classesWith (Y Nine) 432
  have hcover : classesWith HasNormalThree 432 ⊆ A ∪ (B ∪ C) := by
    rintro _ ⟨E, ⟨hE, N, hn, hN⟩, rfl⟩
    let : N.Normal := hn
    let Q := FiniteGrp.of (E ⧸ N)
    have hQ : Nat.card Q = 144 := by
      change Nat.card (E ⧸ N) = 144
      rw [← N.index_eq_card, N.index_eq_card_div, hE, hN]
    have hS : ExtensionOfKernelOrder 3 Q E :=
      hN ▸ extensionOfKernelOrder_of_quotient N (MulEquiv.refl _)
    by_cases hN₉ : Nine Q
    · exact Or.inr (Or.inr ⟨E, ⟨hE, Q, hQ, hN₉, hS⟩, rfl⟩)
    rcases order_one_hundred_forty_four_normal_sylow_or_three Q hQ with h | h | h
    · exact Or.inl ⟨E, ⟨hE, Q, hQ, h, hS⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨E, ⟨hE, Q, hQ, ⟨h, hN₉⟩, hS⟩, rfl⟩)
    · exact (hN₉ h).elim
  have hfin : (A ∪ (B ∪ C)).Finite :=
    (classesWith_finite _ _).union ((classesWith_finite _ _).union (classesWith_finite _ _))
  have hA : A.ncard ≤ 88704 :=
    (gWith_extensionOfKernelOrder_by_restricted_quotient_le HasNormalSylowTwo 3 144 224
      (fun Q hQ _ => order_three_extensions_of_one_hundred_forty_four_le Q hQ)).trans
      (Nat.mul_le_mul_right 224 normal_sylow_two_order144_le_396)
  have hB : B.ncard ≤ 225792 :=
    (gWith_extensionOfKernelOrder_by_restricted_quotient_le ThreeOnly 3 144 224
      (fun Q hQ _ => order_three_extensions_of_one_hundred_forty_four_le Q hQ)).trans
      (Nat.mul_le_mul_right 224 normal_three_without_normal_nine_order144_le)
  have hNormalNine (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 144) (h : Nine Q) :
      gWith (ExtensionOfKernelOrder 3 Q) 432 ≤ 43 := by
    obtain ⟨P, hn, hP⟩ := h
    let : P.Normal := hn
    exact order_three_extensions_of_normal_nine_quotient_le Q hQ P hP
  have hC : C.ncard ≤ 73444 :=
    (gWith_extensionOfKernelOrder_by_restricted_quotient_le Nine 3 144 43 hNormalNine).trans
      (Nat.mul_le_mul_right 43 normal_nine_count)
  calc
    _ ≤ (A ∪ (B ∪ C)).ncard := Set.ncard_le_ncard hcover hfin
    _ ≤ A.ncard + (B ∪ C).ncard := Set.ncard_union_le _ _
    _ ≤ A.ncard + (B.ncard + C.ncard) := Nat.add_le_add_left (Set.ncard_union_le _ _) _
    _ ≤ 387940 := Nat.add_le_add hA (Nat.add_le_add hB hC)

/-- There are at most 669172 isomorphism classes of groups of order 432. -/
theorem g_four_hundred_thirty_two_le_669172 : g 432 ≤ 669172 := by
  let A := classesWith HasNormalThree 432
  let B := classesWith (fun G => ∃ Q : FiniteGrp.{0}, Nat.card Q = 48 ∧
    HasSplitPresentation (FiniteGrp.of (Multiplicative (ZMod 3 × ZMod 3))) Q G) 432
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 432} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    by_cases ha : HasNormalThree G
    · exact Or.inl ⟨G, ⟨hG, ha⟩, rfl⟩
    obtain ⟨K, hn, hK | hK | hK⟩ := exists_normal_odd_at_four_hundred_thirty_two G hG
    · exact (ha ⟨K, hn, hK⟩).elim
    · let : K.Normal := hn
      obtain ⟨hcube, Q, hQ, φ, ⟨e⟩⟩ := order_four_hundred_thirty_two_split_of_normal_nine
        hG K hK ha
      obtain ⟨u⟩ := elementary_of_card_nine_and_cube_one hK hcube
      let v := e.trans (SemidirectProduct.congr' u (MulEquiv.refl Q))
      exact Or.inr ⟨G, ⟨hG, FiniteGrp.of Q, hQ, _, ⟨v⟩⟩, rfl⟩
    · exact Or.inl ⟨G, ⟨hG, normal_three_of_normal_twenty_seven_order432 G hG ⟨K, hn, hK⟩⟩, rfl⟩
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ 669172 := Nat.add_le_add normal_three_four_hundred_thirty_two_classes_le_387940
      order_four_hundred_thirty_two_plane_splits_le_281232

end Erdos1160

/--
info: 'Erdos1160.g_four_hundred_thirty_two_le_669172' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_four_hundred_thirty_two_le_669172
