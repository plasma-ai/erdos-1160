module

public import Erdos1160.Classes

import Erdos1160.BinaryFourSylowTwoInvolutions
import Erdos1160.BinaryTernaryMovingDimensions
import all Erdos1160.GeneratorExtensionCount
import all Erdos1160.OrderTwoHundredEightyEightElementaryKernel
import all Erdos1160.SemidirectExtensionSection

/-!
# Square data for the elementary binary kernel at order 288

The action of the complement lift has square one. The kernel coordinate
of the lift square lies in the fixed subgroup of the odd action.
-/

@[expose] public section

open CategoryTheory Finset SemidirectProduct

namespace Erdos1160

private theorem card_binary_four_fixed_of_nontrivial_cube_one
    (a : MulAut BinaryFour288) (ha : a ^ 3 = 1) (hne : a ≠ 1) :
    Nat.card {x : BinaryFour288 // a x = x} ≤ 4 := by
  let e := binaryMulAutLinearEquiv (Fin 4 → ZMod 2)
  let v := e a
  have hc : v ^ 3 = 1 := by change e a ^ 3 = 1; rw [← map_pow, ha, map_one]
  have hv : v ≠ 1 := fun h => hne (e.injective (h.trans (map_one e).symm))
  have hV : Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 4 := by simp
  have hdim := ternaryFixed_finrank_add_moving v hc
  have hmov := ternary_moving_finrank_eq_two_or_four v hc hv (hV.le.trans (by decide))
  rw [hV] at hdim
  have hF : Module.finrank (ZMod 2) (ternaryFixed v) ≤ 2 := by omega
  let efix : {x : BinaryFour288 // a x = x} ≃ ternaryFixed v :=
    Multiplicative.toAdd.subtypeEquiv fun x => by
      rw [mem_ternaryFixed_iff]
      change a x = x ↔ (a x).toAdd = x.toAdd
      exact Multiplicative.toAdd.injective.eq_iff.symm
  rw [Nat.card_congr efix, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  exact Nat.pow_le_pow_right (by decide) hF

private def order288FixedDefects {H : Type} [Group H] (f : H →* MulAut BinaryFour288) :=
  {x : BinaryFour288 // ∀ h : H, f h x = x}

private theorem card_order288_fixed_defects_nontrivial_le {H : Type} [Group H] [Finite H]
    (hH : Nat.card H = 9) (f : H →* MulAut BinaryFour288) (hf : f ≠ 1) :
    Nat.card (order288FixedDefects f) ≤ 4 := by
  classical
  have hx : ∃ x : H, f x ≠ 1 := by
    by_contra! h
    exact hf (MonoidHom.ext h)
  obtain ⟨x, hx⟩ := hx
  have hx9 : x ^ 9 = 1 := hH ▸ pow_card_eq_one' (x := x)
  have hrot : ∃ y : H, (f y) ^ 3 = 1 ∧ f y ≠ 1 := by
    by_cases hx3 : (f x) ^ 3 = 1
    · exact ⟨x, hx3, hx⟩
    · refine ⟨x ^ 3, ?_, ?_⟩
      · rw [← map_pow, ← pow_mul, show (3 : ℕ) * 3 = 9 by decide, hx9, map_one]
      · simpa only [map_pow] using hx3
  obtain ⟨y, hy, hy'⟩ := hrot
  let i (z : order288FixedDefects f) : {x : BinaryFour288 // f y x = x} :=
    ⟨z.val, z.property y⟩
  have hi : Function.Injective i := by
    intro u v huv
    exact Subtype.ext (congrArg (fun z : {x : BinaryFour288 // f y x = x} => z.val) huv)
  exact (Nat.card_le_card_of_injective i hi).trans
    (card_binary_four_fixed_of_nontrivial_cube_one (f y) hy hy')

private theorem order288_complement_square_data {E H T : Type} [Group E] [Group H]
    [Group T] [Finite T] {φ : T →* MulAut H}
    {S : GroupExtension BinaryFour288 E (H ⋊[φ] T)} (D : S.SemidirectSection)
    (hT : Nat.card T = 2) (t : T) :
    let l := D.complementLift t
    let k := D.toSection.kernelCoordinate (l * l)
    (S.conjAct l) ^ 2 = 1 ∧ ∀ h : H, (S.conjAct.comp D.normalLift) h k = k := by
  dsimp only
  let l := D.complementLift t
  let k := D.toSection.kernelCoordinate (l * l)
  have ht : t ^ 2 = 1 := hT ▸ pow_card_eq_one' (x := t)
  have hq : S.rightHom (l * l) = 1 := by
    change S.rightHom (D.complementLift t * D.complementLift t) = 1
    rw [map_mul, D.complementLift_rightHom,
      ← (map_mul (SemidirectProduct.inr : T →* H ⋊[φ] T)), ← pow_two, ht, map_one]
  have hk : S.inl k = l * l := by
    change S.inl (D.toSection.kernelCoordinate (l * l)) = l * l
    rw [GroupExtension.SemidirectSection.inl_kernelCoordinate_eq, hq, D.section_one, inv_one, mul_one]
  constructor
  · have ha : S.conjAct (S.inl k) = 1 := by
      apply MulEquiv.ext
      intro y
      apply S.inl_injective
      rw [S.inl_conjAct_comm]
      change S.inl k * S.inl y * (S.inl k)⁻¹ = S.inl y
      rw [← map_inv, ← map_mul, ← map_mul, mul_comm k y, mul_assoc, mul_inv_cancel, mul_one]
    change S.conjAct l ^ 2 = 1
    rw [← map_pow, pow_two, ← hk, ha]
  · intro y
    have htφ₂ : φ t (φ t y) = y := by
      have htφ : (φ t) ^ 2 = 1 := by rw [← map_pow, ht, map_one]
      simpa only [pow_two, MulAut.mul_apply, MulAut.one_apply] using
        congrArg (fun b : MulAut H => b y) htφ
    have hc (z : H) : l * D.normalLift z = D.normalLift (φ t z) * l := D.commute t z
    have hcomm : (l * l) * D.normalLift y = D.normalLift y * (l * l) := by
      calc
        _ = l * (l * D.normalLift y) := mul_assoc _ _ _
        _ = l * (D.normalLift (φ t y) * l) := by rw [hc y]
        _ = (l * D.normalLift (φ t y)) * l := (mul_assoc _ _ _).symm
        _ = (D.normalLift (φ t (φ t y)) * l) * l := by rw [hc (φ t y)]
        _ = _ := by rw [htφ₂, mul_assoc]
    apply S.inl_injective
    change S.inl (S.conjAct (D.normalLift y) k) = S.inl k
    rw [S.inl_conjAct_comm, hk, ← hcomm, mul_assoc, mul_inv_cancel, mul_one]

private theorem gWith_binaryFour288_semidirect_sharp_le {H T : Type} [Group H] [Finite H]
    [Group T] [Finite T] (φ : T →* MulAut H) (hH : Nat.card H = 9) (hT : Nat.card T = 2) :
    gWith (fun E => Nonempty (GroupExtension BinaryFour288 E (H ⋊[φ] T))) 288 ≤ 9408 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Finite (MulAut BinaryFour288) := Finite.of_injective
    (fun a : MulAut BinaryFour288 => (a : BinaryFour288 → BinaryFour288)) DFunLike.coe_injective
  let : Finite (H →* MulAut BinaryFour288) := Finite.of_injective
    (fun f : H →* MulAut BinaryFour288 => (f : H → MulAut BinaryFour288)) DFunLike.coe_injective
  let N := BinaryFour288
  let Q := H ⋊[φ] T
  let P (E : FiniteGrp.{0}) := Nonempty (GroupExtension N E Q)
  let X := classesWith P 288
  let R : Sylow 3 (MulAut N) := default
  let F := {f : H →* MulAut N // f.range ≤ R}
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨t, ht, htAll⟩ := (Nat.card_eq_two_iff' (1 : T)).mp hT
  have hcases (s : T) : s = 1 ∨ s = t :=
    (em (s = 1)).imp_right (htAll s)
  have hTp : IsPGroup 2 T := IsPGroup.of_card (n := 1) (hT.trans (pow_one 2).symm)
  have hRep (x : X) : ∃ E : FiniteGrp.{0}, ∃ S : GroupExtension N E Q,
      ∃ D : S.SemidirectSection, (S.conjAct.comp D.normalLift).range ≤ R ∧
        S.conjAct (D.complementLift t) ∈ normalizerSylowTwo (S.conjAct.comp D.normalLift).range ∧
        cls E = x.val := by
    obtain ⟨E, ⟨_, ⟨S⟩⟩, he⟩ := x.property
    obtain ⟨S', D, hA, hB⟩ := exists_normalized_binaryFour288_section hH hTp t R S
    exact ⟨E, S', D, hA, hB, he⟩
  choose E S D hA hB hc using hRep
  let Fiber (f : F) :=
    {b : normalizerSylowTwo f.val.range // b ^ 2 = 1} × order288FixedDefects f.val
  let (f : F) : Finite (Fiber f) := by
    let : Finite (order288FixedDefects f.val) := Finite.of_injective
      (fun x : order288FixedDefects f.val => x.val) Subtype.val_injective
    exact inferInstanceAs
      (Finite ({b : normalizerSylowTwo f.val.range // b ^ 2 = 1} × order288FixedDefects f.val))
  let Y := Σ f : F, Fiber f
  let : Finite Y := inferInstanceAs (Finite (Σ f : F, Fiber f))
  let c (x : X) : Y := by
    have hs := order288_complement_square_data (D x) hT t
    refine ⟨⟨(S x).conjAct.comp (D x).normalLift, hA x⟩,
      ⟨⟨(S x).conjAct ((D x).complementLift t), hB x⟩, Subtype.ext hs.1⟩,
      ⟨(D x).toSection.kernelCoordinate ((D x).complementLift t * (D x).complementLift t), hs.2⟩⟩
  have hi : Function.Injective c := by
    intro x y h
    let z (_ : Unit) : T := t
    let word (s : T) : FreeGroup Unit := if s = 1 then 1 else FreeGroup.of ()
    have hw (s : T) : FreeGroup.lift z (word s) = s := by
      rcases hcases s with rfl | rfl
      · simp [word]
      · simp [word, z, ht]
    let l (x : X) (_ : Unit) := (D x).complementLift t
    have hl (x : X) (i : Unit) : (S x).rightHom (l x i) = inr (z i) :=
      (D x).complementLift_rightHom t
    have hv (x : X) (s : T) : (D x).complementLift s = FreeGroup.lift (l x) (word s) := by
      rcases hcases s with rfl | rfl
      · simp [word, (D x).complementLift_one]
      · simp [word, l, ht]
    have ha := congrArg (fun u : Y => u.1.val) h
    have hb := congrArg (fun u : Y => (u.2.1.val : MulAut N)) h
    have hs := congrArg (fun u : Y => u.2.2.val) h
    have hf (s : T) (i : Unit) : (D x).toSection.kernelCoordinate ((D x).complementLift s * l x i) =
        (D y).toSection.kernelCoordinate ((D y).complementLift s * l y i) := by
      rcases hcases s with rfl | rfl
      · simp only [(D x).complementLift_one, (D y).complementLift_one, one_mul]
        change (D x).toSection.kernelCoordinate ((D x).complementLift t) =
          (D y).toSection.kernelCoordinate ((D y).complementLift t)
        rw [← (D x).section_inr t, ← (D y).section_inr t,
          GroupExtension.kernelCoordinate_section, GroupExtension.kernelCoordinate_section]
      · exact hs
    apply Subtype.ext
    exact (hc x).symm.trans (((cls_eq_iff _ _).mpr
      (nonempty_mulEquiv_of_semidirect_extension_data (D x) (D y) z word hw
        (l x) (l y) (hl x) (hl y) (hv x) (hv y) ha (fun _ => hb) hf)).trans (hc y))
  have htriv : (1 : H →* MulAut N).range ≤ R := by simp
  let f₀ : F := ⟨1, htriv⟩
  have hdefs (f : F) : Nat.card (order288FixedDefects f.val) ≤ 4 + if f = f₀ then 12 else 0 := by
    by_cases hf : f = f₀
    · rw [ite_eq_left hf]
      change Nat.card (order288FixedDefects f.val) ≤ 16
      exact (Nat.card_le_card_of_injective (fun x : order288FixedDefects f.val => x.val)
        Subtype.val_injective).trans_eq card_binaryFour288
    · rw [ite_eq_right hf, add_zero]
      exact card_order288_fixed_defects_nontrivial_le hH f.val
        (fun h => hf (Subtype.ext h))
  have hmark : (∑ f : F, if f = f₀ then (12 : ℕ) else 0) = 12 := by
    rw [Finset.sum_ite_eq' Finset.univ f₀, ite_eq_left (Finset.mem_univ f₀)]
  have hFsum : (∑ f : F, (4 + if f = f₀ then 12 else 0)) = 4 * Nat.card F + 12 := by
    rw [Finset.sum_add_distrib, hmark, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, Nat.nsmul_eq_mul, Nat.mul_comm (Nat.card F) 4]
  have hY : Nat.card Y ≤ 9408 := by
    calc
      _ = ∑ f : F, Nat.card (Fiber f) := Nat.card_sigma
      _ ≤ ∑ f : F, 28 * (4 + if f = f₀ then 12 else 0) := by
        apply sum_le_sum
        intro f _
        change Nat.card ({b : normalizerSylowTwo f.val.range // b ^ 2 = 1} ×
          order288FixedDefects f.val) ≤ _
        rw [Nat.card_prod]
        exact Nat.mul_le_mul
          (card_binary_four_aut_pgroup_squares_le _ (isPGroup_normalizerSylowTwo f.val.range))
          (hdefs f)
      _ = 28 * (4 * Nat.card F + 12) := by rw [← mul_sum, hFsum]
      _ ≤ 9408 := by
        have hF : Nat.card F ≤ 81 := card_binaryFour288_odd_actions_le hH R
        omega
  exact (Nat.card_le_card_of_injective c hi).trans hY

private theorem gWith_binaryFour288_fixed_quotient_sharp_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 18) :
    gWith (fun E => Nonempty (GroupExtension BinaryFour288 E Q)) 288 ≤ 9408 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let H : Sylow 3 Q := default
  obtain ⟨hH, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul H
    (a := 2) (k := 2) hQ (by decide)
  let : (H : Subgroup Q).Normal := Subgroup.normal_of_index_eq_two hi
  have hc : Nat.Coprime (Nat.card H) H.index := by rw [hH, hi]; decide
  obtain ⟨T, hT⟩ := Subgroup.exists_right_complement'_of_coprime hc
  have hTcard : Nat.card T = 2 := hT.symm.index_eq_card.symm.trans hi
  let φ : T →* MulAut H :=
    H.normalizerMonoidHom.comp (Subgroup.inclusion (H.normalizer_eq_top ▸ le_top))
  let e : Q ≃* H ⋊[φ] T := (SemidirectProduct.mulEquivSubgroup hT).symm
  refine (Set.ncard_le_ncard ?_ (classesWith_finite _ _)).trans
    (gWith_binaryFour288_semidirect_sharp_le φ hH hTcard)
  rintro _ ⟨E, ⟨hE, ⟨S⟩⟩, rfl⟩
  exact ⟨E, ⟨hE, ⟨changeQuotient e S⟩⟩, rfl⟩

/-- At most 47040 classes of groups of order 288 admit an extension by
an elementary abelian kernel of order sixteen and quotient of order eighteen. -/
theorem gWith_order_two_hundred_eighty_eight_elementary_kernel_le_47040 :
    gWith (fun E => ∃ K : Subgroup E, ∃ _ : K.Normal,
      Nonempty (K ≃* Multiplicative (Fin 4 → ZMod 2)) ∧ Nat.card (E ⧸ K) = 18) 288 ≤ 47040 := by
  let P (Q E : FiniteGrp.{0}) := Nonempty (GroupExtension BinaryFour288 E Q)
  have h := gWith_by_kernel_le P 18 288 9408
    (fun _ _ _ e ⟨S⟩ => ⟨changeQuotient e.symm S⟩) gWith_binaryFour288_fixed_quotient_sharp_le
  refine (Set.ncard_le_ncard ?_ (classesWith_finite _ _)).trans
    (h.trans (Nat.mul_le_mul_right 9408 g_eighteen_le_five))
  rintro _ ⟨E, ⟨hE, K, hKn, ⟨e⟩, hK⟩, rfl⟩
  let : K.Normal := hKn
  exact ⟨E, ⟨hE, FiniteGrp.of (E ⧸ K), hK,
    ⟨changeKernel e.symm (extensionOfQuotient K (MulEquiv.refl _))⟩⟩, rfl⟩

/--
info: 'Erdos1160.gWith_order_two_hundred_eighty_eight_elementary_kernel_le_47040' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gWith_order_two_hundred_eighty_eight_elementary_kernel_le_47040

end Erdos1160
