module

public import Erdos1160.SixteenTwoTwoFirstSylowCensus
public import Erdos1160.RankFiveOuterElementaryCensus
public import Mathlib.Algebra.Group.Subgroup.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.FinCases

/-!
# Independent tuples in the first reference Sylow group

A multiplication label embeds the first two entries into signature and
scalar slots. For each independent commuting pair its four span elements
are excluded from the possible third entries.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open scoped BigOperators

/-- The entries that extend a marked pair to an independent commuting triple. -/
abbrev FirstSylowThird {G : Type*} [Group G] (p : IndependentInvolutionPairs G) :=
  {z : G // z ^ 2 = 1 ∧ Commute p.val.1 z ∧ Commute p.val.2 z ∧
    z ≠ 1 ∧ z ≠ p.val.1 ∧ z ≠ p.val.2 ∧ z ≠ p.val.1 * p.val.2}

local notation "L" => SixteenTwoTwoFirstSylowLabel

private abbrev Slot := Fin 20 × Fin 4

private def slot (x : L) : Slot :=
  (sixteenTwoTwoFirstInvolutionSignature x, sixteenTwoTwoFirstInvolutionDigit x)

private theorem slot_readback (x : L)
    (h : sixteenTwoTwoFirstSylowMul x x = sixteenTwoTwoFirstSylowOne) :
    sixteenTwoTwoFirstInvolutionLabel (slot x).1 (slot x).2 = x :=
  sixteenTwoTwo_first_involution_readback x h

private theorem slot_of_one : slot sixteenTwoTwoFirstSylowOne = (0, 0) := by
  decide +kernel

private def PairSlots (i j : Fin 20) :=
  {d : Fin 4 × Fin 4 // sixteenTwoTwoFirstSigCommutes i j = true ∧
    (i, d.1) ≠ ((0, 0) : Slot) ∧ (j, d.2) ≠ ((0, 0) : Slot) ∧ (i, d.1) ≠ (j, d.2)}

private instance (i j : Fin 20) : Fintype (PairSlots i j) := by
  unfold PairSlots
  infer_instance

private abbrev PairCode := Σ ij : Fin 20 × Fin 20, PairSlots ij.1 ij.2

private theorem card_pairSlots (i j : Fin 20) :
    Nat.card (PairSlots i j) = sixteenTwoTwoFirstPairWeight i j := by
  rw [Nat.card_eq_fintype_card]
  revert i j
  intro i
  fin_cases i <;> decide +kernel

private theorem card_pairCode : Nat.card PairCode = 2706 := by
  rw [Nat.card_sigma, Fintype.sum_prod_type]
  simpa only [card_pairSlots] using sixteenTwoTwo_first_pair_weight_sum

private def CommonSlots (i j : Fin 20) :=
  {d : Slot // sixteenTwoTwoFirstSigCommutes i d.1 = true ∧
    sixteenTwoTwoFirstSigCommutes j d.1 = true}

private instance (i j : Fin 20) : Fintype (CommonSlots i j) := by
  unfold CommonSlots
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem card_commonSlots (i j : Fin 20) :
    Nat.card (CommonSlots i j) = sixteenTwoTwoFirstCommonWeight i j := by
  rw [Nat.card_eq_fintype_card]
  revert i j
  intro i
  fin_cases i <;> decide +kernel

section
variable {G : Type*} [Group G]
variable (label : G → L) (hinj : Function.Injective label)
variable (hone : label 1 = sixteenTwoTwoFirstSylowOne)
variable (hmul : ∀ a b, label (a * b) = sixteenTwoTwoFirstSylowMul (label a) (label b))

include hone hmul in
private theorem label_square {x : G} (h : x ^ 2 = 1) :
    sixteenTwoTwoFirstSylowMul (label x) (label x) = sixteenTwoTwoFirstSylowOne := by
  rw [← hmul, ← pow_two, h, hone]

include hinj hone hmul in
private theorem slot_inj_of_square {x y : G} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1)
    (h : slot (label x) = slot (label y)) : x = y := by
  apply hinj
  rw [← slot_readback (label x) (label_square label hone hmul hx),
    ← slot_readback (label y) (label_square label hone hmul hy), h]

include hone in
private theorem slot_one : slot (label 1) = (0, 0) := by
  rw [hone, slot_of_one]

include hone hmul in
private theorem slot_commutes {x y : G} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (h : Commute x y) :
    sixteenTwoTwoFirstSigCommutes (slot (label x)).1 (slot (label y)).1 = true := by
  apply (sixteenTwoTwo_first_involution_commute_iff _ _ _ _).mp
  change sixteenTwoTwoFirstSylowMul
      (sixteenTwoTwoFirstInvolutionLabel (slot (label x)).1 (slot (label x)).2)
      (sixteenTwoTwoFirstInvolutionLabel (slot (label y)).1 (slot (label y)).2) =
    sixteenTwoTwoFirstSylowMul
      (sixteenTwoTwoFirstInvolutionLabel (slot (label y)).1 (slot (label y)).2)
      (sixteenTwoTwoFirstInvolutionLabel (slot (label x)).1 (slot (label x)).2)
  rw [slot_readback (label x) (label_square label hone hmul hx),
    slot_readback (label y) (label_square label hone hmul hy), ← hmul, ← hmul, h.eq]

include label hinj hone hmul in
private def pairAddress (p : IndependentInvolutionPairs G) : PairCode := by
  let x := p.val.1
  let y := p.val.2
  have hx : x ^ 2 = 1 := p.property.1
  have hy : y ^ 2 = 1 := p.property.2.1
  have hc : Commute x y := p.property.2.2.1
  have hx₁ : x ≠ 1 := p.property.2.2.2.1
  have hy₁ : y ≠ 1 := p.property.2.2.2.2.1
  have hxy : x ≠ y := p.property.2.2.2.2.2
  let a := slot (label x)
  let b := slot (label y)
  refine ⟨(a.1, b.1), (a.2, b.2), slot_commutes label hone hmul hx hy hc, ?_, ?_, ?_⟩
  · intro h
    exact hx₁ (slot_inj_of_square label hinj hone hmul hx (by simp)
      (h.trans (slot_one label hone).symm))
  · intro h
    exact hy₁ (slot_inj_of_square label hinj hone hmul hy (by simp)
      (h.trans (slot_one label hone).symm))
  · exact fun h => hxy (slot_inj_of_square label hinj hone hmul hx hy h)

private theorem pairAddress_injective :
    Function.Injective (pairAddress label hinj hone hmul) := by
  intro x y h
  have hc := congrArg (fun p : PairCode =>
    ((p.1.1, p.2.val.1), (p.1.2, p.2.val.2))) h
  exact Subtype.ext (Prod.ext
    (slot_inj_of_square label hinj hone hmul x.property.1 y.property.1 (congrArg Prod.fst hc))
    (slot_inj_of_square label hinj hone hmul x.property.2.1 y.property.2.1 (congrArg Prod.snd hc)))

include label hinj hone hmul in
/-- The 79 nonidentity involution slots bound the first entries. -/
theorem firstSylow_nonidentity_involutions_le :
    Nat.card (NonidentityInvolutions G) ≤ 79 := by
  let e : {x : G // x ^ 2 = 1 ∧ x ≠ 1} → {d : Slot // d ≠ ((0, 0) : Slot)} :=
    fun x => ⟨slot (label x.val), fun h => x.property.2
      (slot_inj_of_square label hinj hone hmul x.property.1 (by simp)
        (h.trans (slot_one label hone).symm))⟩
  refine (Nat.card_le_card_of_injective e ?_).trans ?_
  · intro x y h
    exact Subtype.ext (slot_inj_of_square label hinj hone hmul x.property.1 y.property.1
      (congrArg Subtype.val h))
  · rw [Nat.card_eq_fintype_card]
    decide +kernel

include label hinj hone hmul in
/-- The pair census bounds independent ordered commuting involutions. -/
theorem firstSylow_independent_pairs_le :
    Nat.card (IndependentInvolutionPairs G) ≤ 2706 :=
  (Nat.card_le_card_of_injective _ (pairAddress_injective label hinj hone hmul)).trans_eq card_pairCode

private def smallWord (x y : G) (i : Fin 4) : G := ![1, x, y, x * y] i

private theorem smallWord_injective (p : IndependentInvolutionPairs G) :
    Function.Injective (smallWord p.val.1 p.val.2) := by
  rcases p with ⟨⟨x, y⟩, hx, hy, hc, hx₁, hy₁, hxy⟩
  have hxy₁ : x * y ≠ 1 := by
    intro h
    apply hxy
    calc
      x = x * (x * y) := by rw [h, mul_one]
      _ = y := by rw [← mul_assoc, ← pow_two, hx, one_mul]
  have hxyx : x * y ≠ x := fun h => hy₁ (mul_left_cancel (h.trans (mul_one x).symm))
  have hxyy : x * y ≠ y := fun h => hx₁ (mul_right_cancel (h.trans (one_mul y).symm))
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp [smallWord, hx₁, hy₁, hxy, hxy₁, hxyx, hxyy,
      Ne.symm hx₁, Ne.symm hy₁, Ne.symm hxy, Ne.symm hxy₁, Ne.symm hxyx, Ne.symm hxyy] at h ⊢

private theorem smallWord_square (p : IndependentInvolutionPairs G) (i : Fin 4) :
    (smallWord p.val.1 p.val.2 i) ^ 2 = 1 := by
  rcases p with ⟨⟨x, y⟩, hx, hy, hc, _⟩
  fin_cases i <;> simp [smallWord, hc.mul_pow, hx, hy]

private theorem smallWord_commutes (p : IndependentInvolutionPairs G) (i : Fin 4) :
    Commute p.val.1 (smallWord p.val.1 p.val.2 i) ∧
      Commute p.val.2 (smallWord p.val.1 p.val.2 i) := by
  rcases p with ⟨⟨x, y⟩, hx, hy, hc, _⟩
  fin_cases i
  · exact ⟨Commute.one_right x, Commute.one_right y⟩
  · exact ⟨Commute.refl x, hc.symm⟩
  · exact ⟨hc, Commute.refl y⟩
  · exact ⟨(Commute.refl x).mul_right hc, hc.symm.mul_right (Commute.refl y)⟩

set_option maxHeartbeats 800000 in
private theorem third_fibre_le (p : IndependentInvolutionPairs G) :
    Nat.card (FirstSylowThird p) ≤
      sixteenTwoTwoFirstThirdWeight (pairAddress label hinj hone hmul p).1.1
        (pairAddress label hinj hone hmul p).1.2 := by
  classical
  let i := (slot (label p.val.1)).1
  let j := (slot (label p.val.2)).1
  let C := CommonSlots i j
  let c (z : G) (hz : z ^ 2 = 1) (h₁ : Commute p.val.1 z) (h₂ : Commute p.val.2 z) : C :=
    ⟨slot (label z), slot_commutes label hone hmul p.property.1 hz h₁,
      slot_commutes label hone hmul p.property.2.1 hz h₂⟩
  let forbidden (k : Fin 4) : C :=
    c (smallWord p.val.1 p.val.2 k) (smallWord_square p k)
      (smallWord_commutes p k).1 (smallWord_commutes p k).2
  have hf : Function.Injective forbidden := by
    intro a b h
    apply smallWord_injective p
    exact slot_inj_of_square label hinj hone hmul (smallWord_square p a) (smallWord_square p b)
      (congrArg Subtype.val h)
  let Bad := Set.range forbidden
  let Good := {z : C // z ∉ Bad}
  have hbad : Nat.card Bad = 4 := by
    rw [Nat.card_congr (Equiv.ofInjective forbidden hf).symm, Nat.card_fin]
  have hsplit : Nat.card Bad + Nat.card Good = sixteenTwoTwoFirstCommonWeight i j := by
    rw [← Nat.card_sum]
    exact (Nat.card_congr (Equiv.sumCompl fun z : C => z ∈ Bad)).trans (card_commonSlots i j)
  have hgood : Nat.card Good = sixteenTwoTwoFirstThirdWeight i j := by
    rw [hbad] at hsplit
    unfold sixteenTwoTwoFirstThirdWeight
    omega
  let e (z : FirstSylowThird p) : Good := by
    refine ⟨c z.val z.property.1 z.property.2.1 z.property.2.2.1, ?_⟩
    rintro ⟨k, hk⟩
    have hz := slot_inj_of_square label hinj hone hmul (smallWord_square p k) z.property.1
      (congrArg Subtype.val hk)
    have h₁ := z.property.2.2.2.1
    have h₂ := z.property.2.2.2.2.1
    have h₃ := z.property.2.2.2.2.2.1
    have h₄ := z.property.2.2.2.2.2.2
    fin_cases k
    · exact h₁ hz.symm
    · exact h₂ hz.symm
    · exact h₃ hz.symm
    · exact h₄ hz.symm
  have he : Function.Injective e := by
    intro z w h
    exact Subtype.ext (slot_inj_of_square label hinj hone hmul z.property.1 w.property.1
      (congrArg (fun a : Good => a.val.val) h))
  exact (Nat.card_le_card_of_injective e he).trans_eq hgood

private theorem card_tripleSlots :
    Nat.card (Σ p : PairCode, Fin (sixteenTwoTwoFirstThirdWeight p.1.1 p.1.2)) = 56280 := by
  calc
    _ = ∑ p : PairCode, Nat.card (Fin (sixteenTwoTwoFirstThirdWeight p.1.1 p.1.2)) :=
      Nat.card_sigma
    _ = ∑ ij : Fin 20 × Fin 20,
        ∑ _ : PairSlots ij.1 ij.2, sixteenTwoTwoFirstThirdWeight ij.1 ij.2 := by
      simp only [Nat.card_fin]
      exact Fintype.sum_sigma (fun p : PairCode => sixteenTwoTwoFirstThirdWeight p.1.1 p.1.2)
    _ = _ := by
      simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, ← Nat.card_eq_fintype_card,
        card_pairSlots, Fintype.sum_prod_type] using sixteenTwoTwo_first_triple_weight_sum

include label hinj hone hmul in
private theorem firstSylow_independent_tripleFibres_le [Finite G] :
    Nat.card (Σ p : IndependentInvolutionPairs G, FirstSylowThird p) ≤ 56280 := by
  let f := pairAddress label hinj hone hmul
  let C (p : PairCode) := Fin (sixteenTwoTwoFirstThirdWeight p.1.1 p.1.2)
  let e (p : IndependentInvolutionPairs G) : FirstSylowThird p ↪ C (f p) :=
    (Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb (third_fibre_le label hinj hone hmul p))
  let g : (Σ p : IndependentInvolutionPairs G, FirstSylowThird p) → Σ p : PairCode, C p :=
    fun w => ⟨f w.1, e w.1 w.2⟩
  have hg : Function.Injective g := by
    rintro ⟨p, x⟩ ⟨q, y⟩ h
    have hp : p = q := pairAddress_injective label hinj hone hmul (congrArg Sigma.fst h)
    subst q
    change (⟨f p, e p x⟩ : Σ p : PairCode, C p) = ⟨f p, e p y⟩ at h
    have hxy : e p x = e p y := eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact congrArg (Sigma.mk p) ((e p).injective hxy)
  exact (Nat.card_le_card_of_injective g hg).trans_eq card_tripleSlots

include label hinj hone hmul in
/-- The third-entry correction bounds the ordered independent commuting triples. -/
theorem firstSylow_independent_triples_le [Finite G] :
    Nat.card (IndependentInvolutionTriples G) ≤ 56280 := by
  let f (w : IndependentInvolutionTriples G) :
      Σ p : IndependentInvolutionPairs G, FirstSylowThird p := by
    rcases w with ⟨⟨x, y, z⟩, hx, hy, hz, hxy, hxz, hyz, hx₁, hy₁, hne, hz₁, hzx, hzy, hzxy⟩
    exact ⟨⟨(x, y), hx, hy, hxy, hx₁, hy₁, hne⟩, z, hz, hxz, hyz, hz₁, hzx, hzy, hzxy⟩
  have hf : Function.Injective f := by
    rintro ⟨⟨x, y, z⟩, hx⟩ ⟨⟨x', y', z'⟩, hy⟩ h
    exact Subtype.ext (congrArg (fun p : Σ p : IndependentInvolutionPairs G, FirstSylowThird p =>
      (p.1.val.1, p.1.val.2, p.2.val)) h)
  exact (Nat.card_le_card_of_injective f hf).trans
    (firstSylow_independent_tripleFibres_le label hinj hone hmul)

end

end Erdos1160
