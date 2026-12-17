module

public import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# The normalized noncentral rank-five chart

The active square has zero leading bit. An active-passive commutator
has leading bit given by the corresponding passive square. Its final
bit can be killed by changing the passive lift. The passive commutators
retain the fixed fibers from the rank-one chart.
-/

@[expose] public section

open Finset

namespace Erdos1160.Higman

/-- The relative square position in the rank-five coefficient array. -/
def rankFiveSquarePair (i : Fin 5) : Idx 5 := ⟨(i, i), le_rfl⟩
/-- The commutator position of index zero and the given index. -/
def rankFiveActivePair (i : Fin 5) : Idx 5 := ⟨(0, i), Fin.zero_le _⟩

/-- The remaining active-coordinate constraints at rank five. -/
def RankFiveActiveBits (c : ThirdLayerRelatorData 5 1) : Prop :=
  (c.coeff (rankFiveSquarePair 0)).1 0 = 0 ∧
    ∀ j : Fin 5, 0 < j → c.coeff (rankFiveActivePair j) = ((c.coeff (rankFiveSquarePair j)).1, 0)

private theorem rankOnePassiveCoefficient_eq {t : ℕ} {a b : ThirdLayerRelatorData 5 1}
    (ha : RankOneThirdLayerRelators (by decide : 1 ≤ 1) t a)
    (hb : RankOneThirdLayerRelators (by decide : 1 ≤ 1) t b)
    (hs : a.lowerSquare = b.lowerSquare) (p : RankOneHPair 5) : a.coeff p.val = b.coeff p.val := by
  rcases a with ⟨ac, s, af⟩
  rcases b with ⟨bc, s', bf⟩
  change s = s' at hs
  subst s'
  obtain ⟨x, hx, hx0, hxt⟩ := ha.2 p
  obtain ⟨y, hy, hy0, hyt⟩ := hb.2 p
  let F := {z : binaryOmega (Additive (AbelianKernel s)) //
    rankOneThirdLayerSigma (by decide : 1 ≤ 1) s z.val = 0 ∧
      abelianKernelLambda s z = rankOneThirdLayerValue t p}
  have hF : Nat.card F ≤ 1 := by
    have h := four_mul_card_rank_one_lift_fiber_le
      (binaryOmega (Additive (AbelianKernel s))) (rankOneThirdLayerSigma (by decide : 1 ≤ 1) s)
      (rankOneThirdLayerSigma_surjective (by decide : 1 ≤ 1) s)
      (abelianKernelLambda s) (abelianKernelOmegaZ s)
      (rankOneThirdLayerSigma_z (by decide : 1 ≤ 1) s) (abelianKernelLambda_z s)
      (rankOneThirdLayerValue t p)
    change 4 * Nat.card F ≤ Nat.card (AbelianKernel s) at h
    rw [card_abelianKernel] at h
    change 4 * Nat.card F ≤ 4 at h
    omega
  let : Subsingleton F := Finite.card_le_one_iff_subsingleton.mp hF
  have hxy : x = y := congrArg Subtype.val
    (Subsingleton.elim (⟨x, hx0, hxt⟩ : F) (⟨y, hy0, hyt⟩ : F))
  apply (rankOneThirdLayerCoordinateEquiv s).injective
  exact hx.symm.trans (congrArg Subtype.val hxy |>.trans hy)

private theorem rankFiveChart_card_le (t : ℕ) :
    Nat.card {c : ThirdLayerRelatorData 5 1 //
      RankOneThirdLayerRelators (by decide : 1 ≤ 1) t c ∧ RankFiveActiveBits c} ≤ 1024 := by
  let X := {c : ThirdLayerRelatorData 5 1 //
    RankOneThirdLayerRelators (by decide : 1 ≤ 1) t c ∧ RankFiveActiveBits c}
  let Y := ZMod 2 × ZMod 2 × (Fin 4 → ThirdLayerCoordinate 1)
  let code (c : X) : Y := (c.val.lowerSquare 0, (c.val.coeff (rankFiveSquarePair 0)).2,
    fun j => c.val.coeff (rankFiveSquarePair j.succ))
  have hi : Function.Injective code := by
    intro a b h
    have hs : a.val.lowerSquare = b.val.lowerSquare := by
      funext i
      rw [Subsingleton.elim i 0]
      exact congrArg Prod.fst h
    have hhead : a.val.coeff (rankFiveSquarePair 0) = b.val.coeff (rankFiveSquarePair 0) := by
      apply Prod.ext
      · funext i
        rw [Subsingleton.elim i 0, a.property.2.1, b.property.2.1]
      · exact congrArg (fun p : Y => p.2.1) h
    have htail (j : Fin 4) : a.val.coeff (rankFiveSquarePair j.succ) = b.val.coeff (rankFiveSquarePair j.succ) :=
      congrArg (fun p : Y => p.2.2 j) h
    have hsq (i : Fin 5) : a.val.coeff (rankFiveSquarePair i) = b.val.coeff (rankFiveSquarePair i) :=
      Fin.cases hhead htail i
    have hact : a.val.action = b.val.action := a.property.1.1.trans b.property.1.1.symm
    have hc : a.val.coeff = b.val.coeff := by
      funext p
      by_cases hd : p.val.1 = p.val.2
      · have he : p = rankFiveSquarePair p.val.1 := Subtype.ext (Prod.ext rfl hd.symm)
        rw [he, hsq]
      have hlt : p.val.1 < p.val.2 := lt_of_le_of_ne p.property hd
      by_cases h0 : p.val.1 = 0
      · have he : p = rankFiveActivePair p.val.2 := Subtype.ext (Prod.ext h0 rfl)
        have hj : 0 < p.val.2 := h0 ▸ hlt
        rw [he, a.property.2.2 _ hj, b.property.2.2 _ hj, hsq]
      · exact rankOnePassiveCoefficient_eq a.property.1 b.property.1 hs
          ⟨p, hlt, Nat.pos_of_ne_zero (fun h => h0 (Fin.ext h))⟩
    apply Subtype.ext
    rcases a with ⟨⟨ac, sa, aa⟩, ha⟩
    rcases b with ⟨⟨bc, sb, ba⟩, hb⟩
    change ac = bc at hc
    change sa = sb at hs
    change aa = ba at hact
    subst bc
    subst sb
    subst ba
    rfl
  apply (Nat.card_le_card_of_injective code hi).trans
  change Nat.card (ZMod 2 × ZMod 2 × (Fin 4 → (Fin 1 → ZMod 2) × ZMod 2)) ≤ 1024
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_prod, Nat.card_fun,
    Nat.card_zmod, Nat.card_fin, Nat.card_fin]
  decide

/-- Three alternating charts and the normalized active bits leave at most
3072 classes at order 128. -/
theorem gWith_rankFive_normalized_thirdLayer_le {P : FiniteGrp.{0} → Prop}
    (hcover : ∀ G : FiniteGrp.{0}, Nat.card G = 128 → P G →
      ∃ (t : ℕ) (c : ThirdLayerRelatorData 5 1), 2 * t ≤ 4 ∧
        RankOneThirdLayerRelators (by decide : 1 ≤ 1) t c ∧
        RankFiveActiveBits c ∧ Nonempty (ThirdLayerChart c G)) :
    gWith P 128 ≤ 3072 := by
  let Q (t : Fin 3) (G : FiniteGrp.{0}) := ∃ c : ThirdLayerRelatorData 5 1,
    (RankOneThirdLayerRelators (by decide : 1 ≤ 1) t.val c ∧ RankFiveActiveBits c) ∧
      Nonempty (ThirdLayerChart c G)
  calc
    _ ≤ ∑ t, gWith (Q t) 128 := by
      apply gWith_le_sum_of_order_cover Q
      intro G hG hP
      obtain ⟨t, c, ht, hc, hbits, hchart⟩ := hcover G hG hP
      exact ⟨⟨t, by omega⟩, c, ⟨hc, hbits⟩, hchart⟩
    _ ≤ ∑ _t : Fin 3, 1024 := Finset.sum_le_sum fun t _ =>
      (gWith_thirdLayerChart_le _).trans (rankFiveChart_card_le t)
    _ = _ := by decide

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_rankFive_normalized_thirdLayer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_rankFive_normalized_thirdLayer_le
