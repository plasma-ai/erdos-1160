module

public import Erdos1160.RankFiveOuterElementaryCensus

import all Erdos1160.RankFiveOuterElementaryCensus
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Sum

/-!
# Counting elementary subgroups by ordered embeddings

Each new basis image avoids the range of the preceding binary subgroup.
Dividing by the number of ordered bases bounds the subgroups of each rank.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators

namespace Erdos1160

private def prependZero {r : ℕ} (v : Fin r → ZMod 2) : Fin (r + 1) → ZMod 2 :=
  Fin.cons 0 v

private def tailInclusion (r : ℕ) : BinaryModel r →* BinaryModel (r + 1) where
  toFun x := Multiplicative.ofAdd (prependZero x.toAdd)
  map_one' := by
    apply Multiplicative.toAdd.injective
    funext i
    change prependZero (0 : Fin r → ZMod 2) i = 0
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [prependZero]
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    funext i
    change prependZero (x.toAdd + y.toAdd) i =
      (prependZero x.toAdd + prependZero y.toAdd) i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [prependZero]

private theorem tailInclusion_injective (r : ℕ) : Function.Injective (tailInclusion r) := by
  intro x y h
  apply Multiplicative.toAdd.injective
  funext j
  have hj := congrArg (fun v : BinaryModel (r + 1) => v.toAdd j.succ) h
  change prependZero x.toAdd j.succ = prependZero y.toAdd j.succ at hj
  simpa only [prependZero, Fin.cons_succ] using hj

private def headBasis (r : ℕ) : BinaryModel (r + 1) :=
  Multiplicative.ofAdd (Pi.single (0 : Fin (r + 1)) 1)

private theorem headBasis_ne_tailInclusion {r : ℕ} (x : BinaryModel r) :
    tailInclusion r x ≠ headBasis r := by
  intro h
  have hz := congrArg (fun v : BinaryModel (r + 1) => v.toAdd 0) h
  change prependZero x.toAdd 0 =
    (Pi.single (0 : Fin (r + 1)) (1 : ZMod 2) : Fin (r + 1) → ZMod 2) 0 at hz
  exact zero_ne_one (by simpa only [prependZero, Fin.cons_zero, Pi.single_eq_same] using hz)

private theorem binary_decompose {r : ℕ} (x : BinaryModel (r + 1)) :
    x = tailInclusion r (Multiplicative.ofAdd (Fin.tail x.toAdd)) *
      (if x.toAdd 0 = 0 then 1 else headBasis r) := by
  apply Multiplicative.toAdd.injective
  funext i
  change x.toAdd i = prependZero (Fin.tail x.toAdd) i +
    (if x.toAdd 0 = 0 then 1 else headBasis r).toAdd i
  rcases Higman.zmod_two_cases (x.toAdd 0) with h | h
  · rw [ite_eq_left h]
    change x.toAdd i = prependZero (Fin.tail x.toAdd) i + 0
    rw [add_zero]
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h
    · rfl
  · have hn : x.toAdd 0 ≠ 0 := fun hzero => one_ne_zero (h.symm.trans hzero)
    rw [ite_eq_right hn]
    change x.toAdd i = prependZero (Fin.tail x.toAdd) i +
      (Pi.single (0 : Fin (r + 1)) (1 : ZMod 2) : Fin (r + 1) → ZMod 2) i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [prependZero, Fin.cons_zero, Pi.single_eq_same, zero_add] using h
    · simp only [prependZero, Fin.cons_succ, Fin.tail, Pi.single_eq_of_ne (Fin.succ_ne_zero j), add_zero]

private def restrictEmbedding {G : Type*} [Group G] {r : ℕ}
    (f : BinaryEmbeddings G (r + 1)) : BinaryEmbeddings G r :=
  ⟨f.val.comp (tailInclusion r), f.property.comp (tailInclusion_injective r)⟩

private theorem embeddingHead_not_mem_range {G : Type*} [Group G] {r : ℕ}
    (f : BinaryEmbeddings G (r + 1)) : f.val (headBasis r) ∉ (restrictEmbedding f).val.range := by
  rintro ⟨x, hx⟩
  exact headBasis_ne_tailInclusion x (f.property hx)

private def embeddingCoordinates {G : Type*} [Group G] {r : ℕ}
    (f : BinaryEmbeddings G (r + 1)) :
    Σ e : BinaryEmbeddings G r, {a : G // a ∉ e.val.range} :=
  ⟨restrictEmbedding f, ⟨f.val (headBasis r), embeddingHead_not_mem_range f⟩⟩

private theorem embeddingCoordinates_injective {G : Type*} [Group G] (r : ℕ) :
    Function.Injective (embeddingCoordinates (G := G) (r := r)) := by
  intro f g h
  have htail := congrArg Sigma.fst h
  have hhead : f.val (headBasis r) = g.val (headBasis r) :=
    congrArg (fun p : Σ e : BinaryEmbeddings G r, {a : G // a ∉ e.val.range} => p.2.val) h
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  rw [binary_decompose x, map_mul, map_mul]
  congr 1
  · exact congrArg (fun e : BinaryEmbeddings G r => e.val (Multiplicative.ofAdd (Fin.tail x.toAdd))) htail
  · split_ifs <;> simp only [map_one, hhead]

private theorem card_complement_binaryRange {G : Type*} [Group G] [Finite G] {r : ℕ}
    (e : BinaryEmbeddings G r) : Nat.card {a : G // a ∉ e.val.range} = Nat.card G - 2 ^ r := by
  classical
  have hr : Nat.card e.val.range = 2 ^ r :=
    (Nat.card_congr (MonoidHom.ofInjective e.property).symm.toEquiv).trans (card_binaryModel r)
  have hsum : Nat.card e.val.range + Nat.card {a : G // a ∉ e.val.range} = Nat.card G := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl fun a : G => a ∈ e.val.range)
  omega

private theorem card_binaryEmbeddings_succ_le {G : Type*} [Group G] [Finite G] (r : ℕ) :
    Nat.card (BinaryEmbeddings G (r + 1)) ≤
      Nat.card (BinaryEmbeddings G r) * (Nat.card G - 2 ^ r) := by
  classical
  let : Finite (BinaryModel r →* G) :=
    Finite.of_injective (fun f : BinaryModel r →* G => (f : BinaryModel r → G)) DFunLike.coe_injective
  let : Fintype (BinaryEmbeddings G r) := Fintype.ofFinite _
  calc
    _ ≤ Nat.card (Σ e : BinaryEmbeddings G r, {a : G // a ∉ e.val.range}) :=
      Nat.card_le_card_of_injective _ (embeddingCoordinates_injective (G := G) r)
    _ = ∑ e : BinaryEmbeddings G r, Nat.card {a : G // a ∉ e.val.range} := Nat.card_sigma
    _ = _ := by
      simp only [card_complement_binaryRange, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card]

private theorem card_binaryEmbeddings_le_product {G : Type*} [Group G] [Finite G] {q : ℕ}
    (hq : Nat.card G ≤ q) (r : ℕ) :
    Nat.card (BinaryEmbeddings G r) ≤ ∏ i : Fin r, (q - 2 ^ i.val) := by
  induction r with
  | zero =>
      let : Finite (BinaryModel 0 →* G) :=
        Finite.of_injective (fun f : BinaryModel 0 →* G => (f : BinaryModel 0 → G))
          DFunLike.coe_injective
      rw [Fin.prod_univ_zero]
      apply Finite.card_le_one_iff_subsingleton.mpr
      constructor
      intro f g
      apply Subtype.ext
      apply MonoidHom.ext
      intro x
      have hx : x = 1 := Subsingleton.elim _ _
      rw [hx, map_one, map_one]
  | succ r ih =>
      rw [Fin.prod_univ_castSucc]
      exact (card_binaryEmbeddings_succ_le (G := G) r).trans
        (Nat.mul_le_mul ih (Nat.sub_le_sub_right hq _))

private theorem glCard_positive (r : ℕ) : 0 < Higman.glCard r := by
  unfold Higman.glCard
  exact Finset.prod_pos fun i _ => Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide) i.isLt)

private theorem elementarySubgroupsAtRank_le_binary_product {G : Type*} [Group G] [Finite G]
    {q : ℕ} (hq : Nat.card G ≤ q) (r : ℕ) :
    Nat.card (ElementarySubgroupsAtRank G r) ≤ (∏ i : Fin r, (q - 2 ^ i.val)) / Higman.glCard r :=
  (Nat.le_div_iff_mul_le (glCard_positive r)).mpr
    ((card_elementarySubgroups_mul_glCard_le (G := G) r).trans (card_binaryEmbeddings_le_product hq r))

/-- Finite elementary subgroups can be counted by successively choosing independent images. -/
theorem card_elementarySubgroups_le_binary_product {G : Type*} [Group G] [Finite G]
    {q : ℕ} (hq : Nat.card G ≤ q) (r : ℕ) :
    Nat.card {H : Subgroup G // (∀ x : H, x ^ 2 = 1) ∧ Nat.card H ≤ 2 ^ r} ≤
      ∑ j : Fin (r + 1), (∏ i : Fin j.val, (q - 2 ^ i.val)) / Higman.glCard j.val := by
  classical
  let : Finite (Subgroup G) := Finite.of_injective (fun H : Subgroup G => (H : Set G))
    SetLike.coe_injective
  let F (j : Fin (r + 1)) := ElementarySubgroupsAtRank G j.val
  let forget (p : Σ j, F j) :
      {H : Subgroup G // (∀ x : H, x ^ 2 = 1) ∧ Nat.card H ≤ 2 ^ r} :=
    ⟨p.2.val, p.2.property.1, p.2.property.2.trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ p.1.isLt))⟩
  have hsurj : Function.Surjective forget := by
    intro H
    obtain ⟨j, ⟨e⟩⟩ := Higman.finite_mulEquiv_binary_of_sq_eq_one H.property.1
    have hH := (Nat.card_congr e.toEquiv).trans (card_binaryModel j)
    have hbound : 2 ^ j ≤ 2 ^ r := hH ▸ H.property.2
    have hj := (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp hbound
    exact ⟨⟨⟨j, Nat.lt_succ_of_le hj⟩, H.val, H.property.1, hH⟩, Subtype.ext rfl⟩
  calc
    _ ≤ Nat.card (Σ j, F j) := Nat.card_le_card_of_surjective _ hsurj
    _ = ∑ j : Fin (r + 1), Nat.card (F j) := Nat.card_sigma
    _ ≤ _ := Finset.sum_le_sum fun j _ => elementarySubgroupsAtRank_le_binary_product hq j.val

/-- A group with at most sixteen elements has at most sixty-seven elementary subgroups
of order at most thirty-two. -/
theorem card_elementarySubgroups_le_67 {G : Type*} [Group G] [Finite G] (h : Nat.card G ≤ 16) :
    Nat.card {H : Subgroup G // (∀ x : H, x ^ 2 = 1) ∧ Nat.card H ≤ 32} ≤ 67 :=
  (card_elementarySubgroups_le_binary_product h 5).trans_eq (by decide +kernel)

/-- A group with at most sixty-four elements has at most 2824 elementary subgroups
of order at most thirty-two. -/
theorem card_elementarySubgroups_le_2824 {G : Type*} [Group G] [Finite G] (h : Nat.card G ≤ 64) :
    Nat.card {H : Subgroup G // (∀ x : H, x ^ 2 = 1) ∧ Nat.card H ≤ 32} ≤ 2824 :=
  (card_elementarySubgroups_le_binary_product h 5).trans_eq (by decide +kernel)

/-- A group with at most 128 elements has at most 29084 elementary subgroups
of order at most thirty-two. -/
theorem card_elementarySubgroups_le_29084 {G : Type*} [Group G] [Finite G] (h : Nat.card G ≤ 128) :
    Nat.card {H : Subgroup G // (∀ x : H, x ^ 2 = 1) ∧ Nat.card H ≤ 32} ≤ 29084 :=
  (card_elementarySubgroups_le_binary_product h 5).trans_eq (by decide +kernel)

end Erdos1160
