module

public import Erdos1160.PrimeSquareSylowSplitCount
import all Erdos1160.Order144NormalNine
import all Erdos1160.OrderTwicePrimeSquare
import Erdos1160.PrimeSquareAutRankReduction
import Erdos1160.PrimeSquareNonsplitTorus
import Erdos1160.TernarySylowTwoWreath

/-!
# Order-196 split counts for cyclic and elementary abelian complements
-/

@[expose] public section

namespace Erdos1160

private theorem card_involutions_of_cyclic_index_le_two {G : Type} [Group G] [Finite G]
    (hG : Nat.card G ≤ 32) (K : Subgroup G) [IsCyclic K] (hK : K.index ≤ 2) :
    Nat.card {x : G // x ^ 2 = 1} ≤ 18 := by
  classical
  let A := {x : K // x ^ 2 = 1}
  let B := {x : G // x ∉ K}
  let code (x : {x : G // x ^ 2 = 1}) : A ⊕ B :=
    if hx : x.val ∈ K then Sum.inl ⟨⟨x.val, hx⟩, K.subtype_injective (by
      rw [map_pow, map_one]
      exact x.property)⟩
    else Sum.inr ⟨x.val, hx⟩
  let forget : A ⊕ B → G := Sum.elim (fun y => y.val.val) Subtype.val
  have hforget (x : {x : G // x ^ 2 = 1}) : forget (code x) = x.val := by
    unfold code
    split <;> rfl
  have hinj : Function.Injective code := by
    intro x y h
    exact Subtype.ext ((hforget x).symm.trans ((congrArg forget h).trans (hforget y)))
  have hA : Nat.card A ≤ 2 := by
    let : Fintype K := Fintype.ofFinite K
    change Nat.card {x : K // x ^ 2 = 1} ≤ 2
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact IsCyclic.card_pow_eq_one_le (by decide : 0 < (2 : ℕ))
  have hsum : Nat.card K + Nat.card B = Nat.card G := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl fun x : G => x ∈ K)
  have hK2 : Nat.card G ≤ 2 * Nat.card K :=
    K.index_mul_card.symm.trans_le (Nat.mul_le_mul_right _ hK)
  have hB : Nat.card B ≤ 16 := by omega
  exact (Nat.card_le_card_of_injective code hinj).trans
    (Nat.card_sum.trans_le (Nat.add_le_add hA hB))

private theorem sylow_square_one_order_forty_nine_le (N : FiniteGrp.{0}) (hN : Nat.card N = 49)
    (S : Sylow 2 (MulAut N)) : Nat.card {x : S // x ^ 2 = 1} ≤ 18 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hS : Nat.card S ≤ 32 := card_sylow_two_mulAut_forty_nine_le hN S
  rcases order_prime_square_models Nat.prime_seven N hN with hc | he
  · obtain ⟨u⟩ := hc
    let : IsCyclic N := u.isCyclic.mpr inferInstance
    let : IsCyclic (MulAut N) := isCyclic_mulAut_of_cyclic_prime_square
      (p := 7) (by decide) hN
    let : IsCyclic S := isCyclic_of_injective S.toSubgroup.subtype S.toSubgroup.subtype_injective
    let : IsCyclic (⊤ : Subgroup S) :=
      isCyclic_of_injective (⊤ : Subgroup S).subtype (⊤ : Subgroup S).subtype_injective
    exact card_involutions_of_cyclic_index_le_two hS ⊤ (by simp)
  · obtain ⟨u⟩ := he
    let c := AddEquiv.toMultiplicative ((LinearEquiv.finTwoArrow (ZMod 7) (ZMod 7)).symm.toAddEquiv)
    let a := (MulAut.congr (u.trans c)).trans (primeCoordinateMulAutEquivGL 7 2)
    let D := S.toSubgroup.map a.toMonoidHom
    let e : S ≃* D := S.toSubgroup.equivMapOfInjective a.toMonoidHom a.injective
    obtain ⟨K, hKcyc, hK⟩ := exists_cyclic_index_le_two_of_prime_square_nonsplit
      (by decide : 7 % 4 = 3) D (S.isPGroup'.map a.toMonoidHom)
    let : IsCyclic K := hKcyc
    have hD : Nat.card D ≤ 32 := (Nat.card_congr e.symm.toEquiv).trans_le hS
    exact (card_square_eq_one_congr e).trans_le (card_involutions_of_cyclic_index_le_two hD K hK)

private abbrev CyclicFour := FiniteGrp.of (Multiplicative (ZMod 4))
private abbrev KleinFour := FiniteGrp.of (Multiplicative (ZMod 2 × ZMod 2))

private theorem cyclic_complement_count (N : FiniteGrp.{0}) (hN : Nat.card N = 49) :
    gWith (HasSplitPresentation N CyclicFour) 196 ≤ 32 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S : Sylow 2 (MulAut N) := default
  let : IsCyclic CyclicFour := inferInstanceAs (IsCyclic (Multiplicative (ZMod 4)))
  have hQ : Nat.card CyclicFour = 2 ^ 2 := by
    change Nat.card (Multiplicative (ZMod 4)) = 2 ^ 2
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    rfl
  exact gWith_split_le_of_sylow_aut N CyclicFour 196 32 1 (IsPGroup.of_card hQ)
    rank_le_one_of_isCyclic S (card_sylow_two_mulAut_forty_nine_le hN S) (by decide)

private theorem klein_complement_count (N : FiniteGrp.{0}) (hN : Nat.card N = 49) :
    gWith (HasSplitPresentation N KleinFour) 196 ≤ 324 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let S : Sylow 2 (MulAut N) := default
  have hQ : Nat.card KleinFour = 2 ^ 2 := by
    change Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 2 ^ 2
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
    rfl
  have hsq (x : KleinFour) : x ^ 2 = 1 := by
    let y : Multiplicative (ZMod 2 × ZMod 2) := x
    have hy : y * y = (1 : Multiplicative (ZMod 2 × ZMod 2)) := by
      apply Multiplicative.toAdd.injective
      have hzero : ∀ z : ZMod 2, z + z = 0 := by decide +kernel
      exact Prod.ext (hzero y.toAdd.1) (hzero y.toAdd.2)
    exact (pow_two x).trans hy
  let : Finite (KleinFour →* S) := Finite.of_injective
    (fun f : KleinFour →* S => (f : KleinFour → S)) DFunLike.coe_injective
  apply gWith_split_le_of_representatives N KleinFour 196 324
  refine ⟨KleinFour →* S, inferInstance, S.toSubgroup.subtype.comp, ?_,
    exists_sylow_action_representatives (IsPGroup.of_card hQ) S⟩
  have hcount := card_square_one_action_hom_le (S := S) hsq
  have hS := sylow_square_one_order_forty_nine_le N hN S
  exact hcount.trans ((Nat.pow_le_pow_left hS _).trans
    (Nat.pow_le_pow_right (by decide : 0 < 18) (rank_le_two_of_card_prime_sq Nat.prime_two hQ)))

/-- Counting actions separately for the two complement types bounds the
number of groups of order 196 by 712. -/
theorem g_one_hundred_ninety_six_le_712 : g 196 ≤ 712 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let A (G : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 49 ∧ HasSplitPresentation N CyclicFour G
  let B (G : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 49 ∧ HasSplitPresentation N KleinFour G
  have hc (d : ℕ) (hd : d ∣ 4) (hm : d ≡ 1 [MOD 7]) : d = 1 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 4) hd
    change d % 7 = 1 % 7 at hm
    omega
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 196} ⊆ classesWith A 196 ∪ classesWith B 196 := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨N, hN, Q, hQ, φ, ⟨u⟩⟩ :=
      split_of_card_prime_pow_mul_of_unique_sylow_count (p := 7) (a := 2)
        (by decide : Nat.Coprime 7 4) hc G hG
    rcases order_prime_square_models Nat.prime_two Q hQ with h | h
    · obtain ⟨e⟩ := h
      let e' : Q ≃* CyclicFour := e
      exact Or.inl ⟨G, ⟨hG, N, hN, _, ⟨u.trans (SemidirectProduct.congr' (MulEquiv.refl N) e')⟩⟩, rfl⟩
    · obtain ⟨e⟩ := h
      let e' : Q ≃* KleinFour := e
      exact Or.inr ⟨G, ⟨hG, N, hN, _, ⟨u.trans (SemidirectProduct.congr' (MulEquiv.refl N) e')⟩⟩, rfl⟩
  have hA := gWith_split_le_of_fixed_complement_bound CyclicFour 49 196 32 cyclic_complement_count
  have hB := gWith_split_le_of_fixed_complement_bound KleinFour 49 196 324 klein_complement_count
  rw [show g 49 = 2 from g_prime_sq Nat.prime_seven] at hA hB
  exact (Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add hA hB))

end Erdos1160

/-- info: 'Erdos1160.g_one_hundred_ninety_six_le_712' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_one_hundred_ninety_six_le_712
