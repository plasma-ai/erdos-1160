module

public import Erdos1160.SemidirectOddActionCover
public import Erdos1160.PrimeMatrixActionCount
import all Erdos1160.GeneratorExtensionCount
import all Erdos1160.GroupExtensionQuotientCount
import Erdos1160.OrderOneHundredFortySeven
import Erdos1160.OrderTwicePrimeSquare
import Erdos1160.SplitActionCount
import Erdos1160.SylowCore
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SchurZassenhaus

/-!
# The elementary binary kernel of order sixteen at order 288

The quotient is a semidirect product of its normal subgroup of order nine
and a complement of order two. One kernel coordinate suffices for the
complement lift, since its transition from the identity is trivial.
-/

@[expose] public section

open CategoryTheory SemidirectProduct

namespace Erdos1160

private abbrev BinaryFour288 := Multiplicative (Fin 4 → ZMod 2)

private theorem card_binaryFour288 : Nat.card BinaryFour288 = 16 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  decide

private theorem card_mulAut_binaryFour288 : Nat.card (MulAut BinaryFour288) = 20160 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.card_congr (primeCoordinateMulAutEquivGL 2 4).toEquiv,
    Matrix.card_GL_field, ZMod.card]
  decide +kernel

private theorem card_normalizerSylowTwo_binaryFour288_le
    (U : Subgroup (MulAut BinaryFour288)) : Nat.card (normalizerSylowTwo U) ≤ 64 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut BinaryFour288) := Finite.of_injective
    (fun e : MulAut BinaryFour288 => (e : BinaryFour288 → BinaryFour288)) DFunLike.coe_injective
  obtain ⟨S, hS⟩ := (isPGroup_normalizerSylowTwo U).exists_le_sylow
  exact (Nat.card_le_card_of_injective (Subgroup.inclusion hS)
    (Subgroup.inclusion_injective hS)).trans
    ((card_sylow_mulAut_prime_coordinates S).trans (by decide)).le

private theorem card_binaryFour288_odd_actions_le {H : Type} [Group H] [Finite H]
    [Fact (Nat.Prime 3)] (hH : Nat.card H = 9) (R : Sylow 3 (MulAut BinaryFour288)) :
    Nat.card {f : H →* MulAut BinaryFour288 // f.range ≤ R} ≤ 81 := by
  let : Finite (MulAut BinaryFour288) := Finite.of_injective
    (fun a : MulAut BinaryFour288 => (a : BinaryFour288 → BinaryFour288)) DFunLike.coe_injective
  let : Finite (H →* R) := Finite.of_injective
    (fun f : H →* R => (f : H → R)) DFunLike.coe_injective
  let X := {f : H →* MulAut BinaryFour288 // f.range ≤ R}
  let f (a : X) : H →* R := a.val.codRestrict R fun h => a.property ⟨h, rfl⟩
  have hf : Function.Injective f := by
    intro a b h
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    exact congrArg (fun c : H →* R => (c x : MulAut BinaryFour288)) h
  have hR : Nat.card R = 9 := by
    rw [R.card_eq_multiplicity, card_mulAut_binaryFour288]
    decide +kernel
  have hRank := rank_le_two_of_card_prime_sq Nat.prime_three hH
  exact (Nat.card_le_card_of_injective f hf).trans <| card_monoidHom_le_card_pow_rank.trans <| by
    rw [hR]
    exact Nat.pow_le_pow_right (by decide) hRank

private theorem exists_normalized_binaryFour288_section {E H T : Type}
    [Group E] [Finite E] [Group H] [Finite H] [Group T] [Finite T] [Fact (Nat.Prime 3)]
    {φ : T →* MulAut H} (hH : Nat.card H = 9) (hT : IsPGroup 2 T) (t : T)
    (R : Sylow 3 (MulAut BinaryFour288)) (S : GroupExtension BinaryFour288 E (H ⋊[φ] T)) :
    ∃ S' : GroupExtension BinaryFour288 E (H ⋊[φ] T), ∃ D : S'.SemidirectSection,
      (S'.conjAct.comp D.normalLift).range ≤ R ∧
      S'.conjAct (D.complementLift t) ∈ normalizerSylowTwo (S'.conjAct.comp D.normalLift).range := by
  let N := BinaryFour288
  let : Finite (MulAut N) := Finite.of_injective
    (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  have hN : Nat.card N = 2 ^ 4 := card_binaryFour288
  have hcop : (Nat.card N).Coprime (Nat.card H) := by rw [hN, hH]; decide
  obtain ⟨α, hα⟩ := S.exists_normalLift_of_coprime_card hcop
  have hsurj := S.surjective_rightHom_normalizer_of_hall_nine_or_fifteen
    (Or.inl rfl) hN hH α hα
  obtain ⟨L, hL, hLn, _, D, hD, hLift⟩ :=
    S.exists_semidirectSection_with_complementLift_in_pSubgroup hT α hα hsurj
  let f := S.conjAct.comp α
  have hp : IsPGroup 3 H := IsPGroup.of_card (n := 2) hH
  obtain ⟨U, hU⟩ := (hp.of_surjective f.rangeRestrict f.rangeRestrict_surjective).exists_le_sylow
  obtain ⟨a, ha⟩ := MulAction.exists_smul_eq (MulAut N) U R
  let S₁ := changeKernel a⁻¹ S
  have hA : (S₁.conjAct.comp α).range ≤ R := by
    have he : S₁.conjAct.comp α = (MulAut.conj a).toMonoidHom.comp f := by
      apply MonoidHom.ext
      intro x
      change (changeKernel a⁻¹ S).conjAct (α x) = _
      rw [conjAct_changeKernel_eq, inv_inv]
      rfl
    rw [he, MonoidHom.range_comp, ← congrArg Sylow.toSubgroup ha]
    exact Subgroup.map_mono hU
  obtain ⟨b, hB, hActions⟩ := exists_changeKernel_normalizerSylowTwo S₁ α L
    (fun _ : Unit => D.complementLift t) hL hLn (fun _ => hLift t)
  let S' := changeKernel b S₁
  let D' : S'.SemidirectSection :=
    ⟨D.normalLift, D.normalLift_rightHom, D.complementLift, D.complementLift_rightHom,
      D.complementLift_one, D.commute⟩
  refine ⟨S', D', ?_, ?_⟩
  · change (S'.conjAct.comp D.normalLift).range ≤ R
    rw [hD, hB]
    exact hA
  · change S'.conjAct (D.complementLift t) ∈ normalizerSylowTwo (S'.conjAct.comp D.normalLift).range
    rw [hD, hB]
    exact hActions ()

private theorem gWith_binaryFour288_semidirect_le {H T : Type} [Group H] [Finite H]
    [Group T] [Finite T] (φ : T →* MulAut H) (hH : Nat.card H = 9) (hT : Nat.card T = 2) :
    gWith (fun E => Nonempty (GroupExtension BinaryFour288 E (H ⋊[φ] T))) 288 ≤ 82944 := by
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
  let Y := Σ f : F, normalizerSylowTwo f.val.range × N
  let c (x : X) : Y :=
    ⟨⟨(S x).conjAct.comp (D x).normalLift, hA x⟩,
      ⟨(S x).conjAct ((D x).complementLift t), hB x⟩,
      (D x).toSection.kernelCoordinate ((D x).complementLift t * (D x).complementLift t)⟩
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
    have hb := congrArg (fun u : Y => (u.2.1 : MulAut N)) h
    have hs := congrArg (fun u : Y => u.2.2) h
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
  have hY : Nat.card Y ≤ 81 * (64 * 16) := by
    calc
      _ = ∑ f : F, Nat.card (normalizerSylowTwo f.val.range × N) := Nat.card_sigma
      _ ≤ ∑ _ : F, 64 * 16 := by
        apply Finset.sum_le_sum
        intro f _
        rw [Nat.card_prod, card_binaryFour288]
        exact Nat.mul_le_mul_right _ (card_normalizerSylowTwo_binaryFour288_le f.val.range)
      _ = Nat.card F * (64 * 16) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]
        rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (card_binaryFour288_odd_actions_le hH R)
  exact (Nat.card_le_card_of_injective c hi).trans hY

private theorem gWith_binaryFour288_fixed_quotient_le (Q : FiniteGrp.{0})
    (hQ : Nat.card Q = 18) :
    gWith (fun E => Nonempty (GroupExtension BinaryFour288 E Q)) 288 ≤ 82944 := by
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
    (gWith_binaryFour288_semidirect_le φ hH hTcard)
  rintro _ ⟨E, ⟨hE, ⟨S⟩⟩, rfl⟩
  exact ⟨E, ⟨hE, ⟨changeQuotient e S⟩⟩, rfl⟩

/-- At most 414720 classes of groups of order 288 admit an extension by
an elementary abelian kernel of order sixteen and quotient of order eighteen. -/
theorem gWith_order_two_hundred_eighty_eight_elementary_kernel_le :
    gWith (fun E => ∃ K : Subgroup E, ∃ _ : K.Normal,
      Nonempty (K ≃* Multiplicative (Fin 4 → ZMod 2)) ∧ Nat.card (E ⧸ K) = 18) 288 ≤ 414720 := by
  let P (Q E : FiniteGrp.{0}) := Nonempty (GroupExtension BinaryFour288 E Q)
  have h := gWith_by_kernel_le P 18 288 82944
    (fun _ _ _ e ⟨S⟩ => ⟨changeQuotient e.symm S⟩) gWith_binaryFour288_fixed_quotient_le
  refine (Set.ncard_le_ncard ?_ (classesWith_finite _ _)).trans
    (h.trans (Nat.mul_le_mul_right 82944 g_eighteen_le_five))
  rintro _ ⟨E, ⟨hE, K, hKn, ⟨e⟩, hK⟩, rfl⟩
  let : K.Normal := hKn
  exact ⟨E, ⟨hE, FiniteGrp.of (E ⧸ K), hK,
    ⟨changeKernel e.symm (extensionOfQuotient K (MulEquiv.refl _))⟩⟩, rfl⟩

/--
info: 'Erdos1160.gWith_order_two_hundred_eighty_eight_elementary_kernel_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gWith_order_two_hundred_eighty_eight_elementary_kernel_le

end Erdos1160
