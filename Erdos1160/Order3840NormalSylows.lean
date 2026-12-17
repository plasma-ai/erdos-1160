module

public import Erdos1160.NormalPrime
public import Erdos1160.OddPartThreeSplitCount

import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.NormalAbelianHallCount
import all Erdos1160.NilpotentActionRepresentatives
import all Erdos1160.OddFifteenActionCover
import Erdos1160.Order1280And1792NormalSylow
import Erdos1160.Order1280Count
import Erdos1160.Order256RankBudget
import Erdos1160.Order768ReducedNormalTwo
import Erdos1160.PrimeSquareAndFifteen
import Erdos1160.SylowCore
import Mathlib.Tactic.IntervalCases

/-!
# The normal Sylow families at order 3840

The normal odd Sylow counts use the complement bounds at orders 768 and
1280. For a normal binary Sylow subgroup, the cyclic complement of order
fifteen acts through representatives chosen at three and then at five.
-/

@[expose] public section

namespace Erdos1160

local instance order3840NormalSylowsPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance order3840NormalSylowsPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- A normal Sylow three subgroup leaves a complement of order 1280. -/
theorem gWith_order3840_normal_three_le : gWith HasNormalThree 3840 ≤ 2148960687015680 := by
  have h1280 : g 1280 ≤ 1678875536731 := calc
    _ ≤ 263 * g 256 + 1161738321920 := order1280_le_of_order256
    _ ≤ 263 * 1966301197 + 1161738321920 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ order256_count_le_1966301197) _
    _ = _ := by decide
  exact (normal_prime_classes_le 3 1280 (by decide)).trans (Nat.mul_le_mul_left 1280 h1280)

/-- A normal Sylow five subgroup leaves a complement of order 768. -/
theorem gWith_order3840_normal_five_le : gWith (HasNormalPrime 5) 3840 ≤ 20666294353152 :=
  (normal_prime_classes_le 5 768 (by decide)).trans (Nat.mul_le_mul_left 768 g_order768_le_reduced)

/-- The union of the normal odd Sylow families at order 3840. -/
theorem gWith_order3840_normal_odd_prime_le :
    gWith (fun G => HasNormalThree G ∨ HasNormalPrime 5 G) 3840 ≤ 2169626981368832 := by
  let A := classesWith HasNormalThree 3840
  let B := classesWith (HasNormalPrime 5) 3840
  have hcover : classesWith (fun G => HasNormalThree G ∨ HasNormalPrime 5 G) 3840 ⊆ A ∪ B := by
    rintro _ ⟨G, ⟨hG, h | h⟩, rfl⟩
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add gWith_order3840_normal_three_le gWith_order3840_normal_five_le

private theorem card_sylow_three_mulAut_order256_le {N : Type} [Group N] [Finite N]
    (hN : Nat.card N = 256) (S : Sylow 3 (MulAut N)) : Nat.card S ≤ 243 := by
  have hd := rank_le_of_card_two_pow N (a := 8) hN
  have he : Group.rank N / 2 ≤ 4 := by omega
  have hf : (Group.rank N / 2).factorial.factorization 3 ≤ 1 := by
    generalize Group.rank N / 2 = d at he ⊢
    interval_cases d <;> decide +kernel
  exact (Nat.le_of_dvd (by positivity)
    (card_sylow_three_mulAut_dvd_three_pow_frattini (IsPGroup.of_card (n := 8) hN) S)).trans
      (Nat.pow_le_pow_right (by decide) (show Group.rank N / 2 +
        (Group.rank N / 2).factorial.factorization 3 ≤ 5 by omega))

private theorem order3840_cyclic_fifteen_action_representatives
    {N P : Type} [Group N] [Finite N] [Group P] [Finite P]
    (hN : Nat.card N = 256) (hP : Nat.card P = 15) :
    HasConjugateHomRepresentatives P (MulAut N) 6075 := by
  let : IsCyclic P := isCyclic_of_card_fifteen hP
  let M := MulAut N
  let : Finite M := Finite.of_injective (fun e : M => (e : N → N)) DFunLike.coe_injective
  let R : Sylow 3 P := default
  let H := R.toSubgroup
  let : H.Normal := inferInstance
  obtain ⟨hR, hindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul R
    (a := 1) (k := 5) hP (by decide)
  obtain ⟨K, hK⟩ := Subgroup.exists_right_complement'_of_coprime R.card_coprime_index
  have hKcard : Nat.card K = 5 :=
    hK.symm.index_eq_card.symm.trans hindex
  have hcomm (x : H) (y : K) : Commute (x : P) (y : P) := mul_comm' _ _
  let e := MulEquiv.ofBijective (H.subtype.noncommCoprod K.subtype hcomm) hK
  let S : Sylow 3 M := default
  have hleft := HasConjugateHomRepresentatives.of_card_prime_pow
    (p := 3) (a := 1) hR S (card_sylow_three_mulAut_order256_le hN S)
  have hright (f : H →* M) :
      HasConjugateHomRepresentatives K (Subgroup.centralizer (f.range : Set M)) (25 ^ 1) := by
    let C := Subgroup.centralizer (f.range : Set M)
    let T : Sylow 5 C := default
    obtain ⟨U, hU⟩ := (T.isPGroup'.map C.subtype).exists_le_sylow
    have hT : Nat.card T ≤ 25 := by
      have hmap : Nat.card (T.toSubgroup.map C.subtype) = Nat.card T :=
        Subgroup.card_map_of_injective C.subtype_injective
      rw [← hmap]
      exact (Subgroup.card_le_of_le hU).trans
        (card_sylow_five_mulAut_le_twenty_five (a := 8) hN (by decide) U)
    exact HasConjugateHomRepresentatives.of_card_prime_pow
      (p := 5) (a := 1) hKcard T hT
  simpa only [pow_one, Nat.reduceMul] using (hleft.prod hright).congr_domain e.symm

/-- A normal binary Sylow subgroup has at most 6075 actions per kernel class. -/
theorem gWith_order3840_normal_two_le : gWith HasNormalSylowTwo 3840 ≤ 11945279771775 := by
  have hcover : classesWith HasNormalSylowTwo 3840 ⊆
      classesWith (HasNormalSubgroupWith (fun _ => True) 256) 3840 := by
    rintro _ ⟨G, ⟨hG, P, hP⟩, rfl⟩
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hcard := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 8) (k := 15) hG (by decide)).1
    exact ⟨G, ⟨hG, P.toSubgroup, hP, trivial, hcard⟩, rfl⟩
  have hfixed (N P : FiniteGrp.{0}) (hN : Nat.card N = 256) (_ : True)
      (hP : Nat.card P = 15) :
      gWith (fun G => ∃ φ : P →* MulAut N, Nonempty (G ≃* N ⋊[φ] P)) 3840 ≤ 6075 := by
    obtain ⟨I, hI, ψ, hA, hrep⟩ := order3840_cyclic_fifteen_action_representatives hN hP
    let : Finite I := hI
    apply gWith_fixed_semidirect_le_of_representatives N P 3840 6075 ψ hA
    intro φ
    obtain ⟨i, u, hu⟩ := hrep φ
    have hcongr : (MulAut.conj u).toMonoidHom.comp
        (φ.comp (MulEquiv.refl P).symm.toMonoidHom) = ψ i := by
      convert hu using 1
      ext x y
      rfl
    refine ⟨i, ⟨?_⟩⟩
    rw [← hcongr]
    exact SemidirectProduct.congr' (φ₁ := φ) u (MulEquiv.refl P)
  have hcount := normal_hall_classes_le_of_action_class_bound (fun _ => True)
    (b := 256) (c := 15) (B := 6075) (by decide) (by decide) hfixed
  have hx : gWith (HasNormalSubgroupWith (fun _ => True) 256) 3840 ≤ g 256 * 6075 := by
    rw [g_fifteen, one_mul] at hcount
    calc
      _ ≤ gWith (fun _ => True) 256 * 6075 := hcount
      _ = _ := by simp only [gWith, g, and_true]
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans
    (hx.trans (Nat.mul_le_mul_right 6075 order256_count_le_1966301197))

/-- All classes of order 3840 with at least one normal Sylow subgroup. -/
theorem gWith_order3840_normal_sylows_le :
    gWith (fun G => HasNormalThree G ∨ HasNormalPrime 5 G ∨ HasNormalSylowTwo G) 3840 ≤
      2181572261140607 := by
  let F : Fin 2 → FiniteGrp.{0} → Prop :=
    ![fun G => HasNormalThree G ∨ HasNormalPrime 5 G, HasNormalSylowTwo]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 3840)
    (P := fun G => HasNormalThree G ∨ HasNormalPrime 5 G ∨ HasNormalSylowTwo G) (by
      rintro G _ (h | h | h)
      · exact ⟨0, Or.inl h⟩
      · exact ⟨0, Or.inr h⟩
      · exact ⟨1, h⟩)
  rw [Fin.sum_univ_two] at h
  exact h.trans (Nat.add_le_add gWith_order3840_normal_odd_prime_le gWith_order3840_normal_two_le)

end Erdos1160

/--
info: 'Erdos1160.gWith_order3840_normal_odd_prime_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order3840_normal_odd_prime_le

/--
info: 'Erdos1160.gWith_order3840_normal_sylows_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order3840_normal_sylows_le
