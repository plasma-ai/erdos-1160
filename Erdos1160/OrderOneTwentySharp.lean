module

public import Erdos1160.OrderOneHundredTwenty
public import Erdos1160.OrderOneTwentyNormalFifteen
import Erdos1160.AlternatingFiveBinaryExtension
import Erdos1160.SymmetricFourFiveActions
import Erdos1160.OrderOneTwentyNormalFiveNormalTwo

/-!
# The order-120 count from the order-24 complements

When the complement to the subgroup of order five has a normal Sylow
three subgroup, the whole group has a normal cyclic subgroup of order
fifteen. The other complements have a normal Sylow two subgroup or
are symmetric on four letters.
-/

@[expose] public section

open CategoryTheory Equiv

namespace Erdos1160

private theorem has_normal_fifteen_of_normal_three_quotient (G : FiniteGrp.{0})
    (hG : Nat.card G = 120) (N : Subgroup G) [N.Normal] (hN : Nat.card N = 5)
    (T : Subgroup (G ⧸ N)) (hTnormal : T.Normal) (hT : Nat.card T = 3) : HasNormalFifteen G := by
  have hquot : Nat.card (G ⧸ N) = 24 := by
    rw [← N.index_eq_card, N.index_eq_card_div, hG, hN]
  let H := T.comap (QuotientGroup.mk' N)
  have hidx : H.index = 8 := by
    rw [T.index_comap_of_surjective (QuotientGroup.mk'_surjective N), T.index_eq_card_div, hquot, hT]
  have hH := H.card_mul_index
  rw [hidx, hG] at hH
  exact ⟨H, hTnormal.comap _, by omega⟩

/-- At most 45 group classes of order 120 have a normal subgroup of order five. -/
theorem normal_five_one_twenty_classes_le_forty_five : gWith (HasNormalPrime 5) 120 ≤ 45 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  obtain ⟨M, hMfin, model, hM, hModels⟩ :=
    exists_models_order_twenty_four_normal_eight_nonnormal_three_actions_on_five
  let : Finite M := hMfin
  let Five := CyclicPrime 5
  let AutFive := MulAut Five
  let S := Perm (Fin 4)
  let : Finite AutFive := Finite.of_injective (fun e : AutFive => (e : Five → Five)) DFunLike.coe_injective
  let : Finite (S →* AutFive) := Finite.of_injective (fun f : S →* AutFive => (f : S → AutFive))
    DFunLike.coe_injective
  let (H : Type) [Group H] [Finite H] (φ : H →* AutFive) : Finite (Five ⋊[φ] H) :=
    Finite.of_equiv (Five × H) SemidirectProduct.equivProd.symm
  let A := classesWith HasNormalFifteen 120
  let C := Set.range (cls ∘ model)
  let symmetricModel (f : S →* AutFive) := FiniteGrp.of (Five ⋊[f] S)
  let D := Set.range (cls ∘ symmetricModel)
  have hsub : classesWith (HasNormalPrime 5) 120 ⊆ A ∪ (C ∪ D) := by
    rintro _ ⟨G, ⟨hG, N, hNnormal, hN⟩, rfl⟩
    let : N.Normal := hNnormal
    have hNidx : N.index = 24 := by rw [N.index_eq_card_div, hG, hN]
    have hcop : (Nat.card N).Coprime N.index := by rw [hN, hNidx]; decide
    obtain ⟨H, hH⟩ := Subgroup.exists_right_complement'_of_coprime hcop
    have hHcard : Nat.card H = 24 := hH.symm.index_eq_card.symm.trans hNidx
    let P : Sylow 3 H := Classical.choice inferInstance
    have hPcard : Nat.card P = 3 := by
      simpa only [pow_one] using
        (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 8) hHcard (by decide)).1
    by_cases hPN : (P : Subgroup H).Normal
    · let π := (QuotientGroup.mk' N).comp H.subtype
      have hπ : Function.Bijective π := Subgroup.isComplement_subgroup_right_iff_bijective.mp hH.symm
      let e := MulEquiv.ofBijective π hπ
      let T := (P : Subgroup H).map e.toMonoidHom
      have hTnormal : T.Normal := hPN.map e.toMonoidHom e.surjective
      have hTcard : Nat.card T = 3 :=
        (Subgroup.card_map_of_injective (f := e.toMonoidHom) e.injective).trans hPcard
      exact Or.inl ⟨G, ⟨hG, has_normal_fifteen_of_normal_three_quotient G hG N hN T hTnormal hTcard⟩, rfl⟩
    have hnot : ¬ HasNormalThree (FiniteGrp.of H) := by
      change ¬ ∃ T : Subgroup H, T.Normal ∧ Nat.card T = 3
      rintro ⟨T, hTnormal, hT⟩
      let Q : Sylow 3 H := Sylow.ofCard T (by rw [hT, hHcard]; decide +kernel)
      let : Unique (Sylow 3 H) := Q.unique_of_normal hTnormal
      exact hPN P.normal_of_subsingleton
    have hFive : Nat.card Five = 5 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    let eN : N ≃* Five := mulEquivOfPrimeCardEq hN hFive
    let hle : H ≤ Subgroup.normalizer (N : Set G) := N.normalizer_eq_top ▸ le_top
    let φ := (MulAut.congr eN).toMonoidHom.comp (N.normalizerMonoidHom.comp (Subgroup.inclusion hle))
    have e : G ≃* Five ⋊[φ] H := (SemidirectProduct.mulEquivSubgroup hH).symm.trans
      (SemidirectProduct.congr' eN (MulEquiv.refl H))
    rcases order_twenty_four_of_nonnormal_three hHcard P hPN with h | h
    · obtain ⟨i, ⟨em⟩⟩ := hModels H hHcard h hnot φ
      exact Or.inr (Or.inl ⟨i, (cls_eq_iff _ G).2 ⟨(e.trans em).symm⟩⟩)
    · obtain ⟨u⟩ := h
      let ψ := φ.comp u.symm.toMonoidHom
      have em : Five ⋊[φ] H ≃* Five ⋊[ψ] S :=
        SemidirectProduct.congr (MulEquiv.refl _) u (fun x => by ext y; simp [ψ])
      exact Or.inr (Or.inr ⟨ψ, (cls_eq_iff _ G).2 ⟨(e.trans em).symm⟩⟩)
  have hA : A.ncard ≤ 39 := normal_fifteen_one_twenty_classes_le
  have hC : C.ncard ≤ 4 := (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans hM
  have hD : D.ncard ≤ 2 := (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans
    card_symmetric_four_actions_on_cyclic_five_le_two
  have hfin : (A ∪ (C ∪ D)).Finite := (classesWith_finite HasNormalFifteen 120).union
    ((Set.finite_range (cls ∘ model)).union (Set.finite_range (cls ∘ symmetricModel)))
  calc
    _ ≤ (A ∪ (C ∪ D)).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ A.ncard + (C ∪ D).ncard := Set.ncard_union_le _ _
    _ ≤ A.ncard + (C.ncard + D.ncard) := Nat.add_le_add_left (Set.ncard_union_le _ _) _
    _ ≤ 45 := by omega

/-- At most 48 isomorphism classes of groups have order 120. -/
theorem g_one_hundred_twenty_le_forty_eight : g 120 ≤ 48 := by
  have hsolv : gWith (fun G => Group.IsSolvable G) 120 ≤ 45 := by
    apply le_trans (Set.ncard_le_ncard ?_ (classesWith_finite (HasNormalPrime 5) 120))
      normal_five_one_twenty_classes_le_forty_five
    rintro _ ⟨G, ⟨hG, hsolv⟩, rfl⟩
    exact ⟨G, ⟨hG, exists_normal_five_of_solvable_card_one_twenty hG⟩, rfl⟩
  have hsplit := g_eq_solvable_add_nonsolvable 120
  have hcount := gWith_nonsolvable_two_pow_mul_fifteen_le_extension_counts 3
  change gWith (fun G => ¬ Group.IsSolvable G) 120 ≤
    gWith (ExtensionOfKernelOrder 2 (alternatingGroup (Fin 5))) 120 +
    gWith (ExtensionOfKernelOrder 1 (Perm (Fin 5))) 120 at hcount
  have hA := gWith_alternatingFive_extensionOfKernelOrder_two_le_two
  have hS := gWith_extensionOfKernelOrder_one_le (Perm (Fin 5)) 120
  omega

/-- info: 'Erdos1160.normal_five_one_twenty_classes_le_forty_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_five_one_twenty_classes_le_forty_five

/-- info: 'Erdos1160.g_one_hundred_twenty_le_forty_eight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_one_hundred_twenty_le_forty_eight

end Erdos1160
