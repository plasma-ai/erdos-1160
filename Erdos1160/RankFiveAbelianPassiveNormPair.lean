module

public import Erdos1160.RankFiveAbelianNormPairCount
import Erdos1160.RankFiveMixedSixteenInversionCount
import all Erdos1160.CommonFixedFrattiniChart
import all Erdos1160.NormalizedElementaryActiveExtension
import all Erdos1160.SingleActiveExtension
import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Restrictions on swaps of two passive lifts

Each passive swap is fixed by all marked actions. Both norm values
remain determined after this common fixed subgroup is imposed.
-/

@[expose] public section

open Finset GroupExtension Subgroup

namespace Erdos1160

private abbrev Q := Multiplicative (Fin 5 → ZMod 2)

/-- The subgroup containing the swap when both lifts centralize the kernel. -/
def rankFivePassiveSwapGroup {N : Type} [CommGroup N] (α : Fin 5 → MulAut N)
    (p : ElementarySwapPosition (Fin 5)) : Subgroup N where
  carrier := {b | α p.val.1 = 1 → α p.val.2 = 1 → ∀ i, α i b = b}
  one_mem' := fun _ _ i => map_one _
  mul_mem' := by intro a b ha hb hi hj i; rw [map_mul, ha hi hj i, hb hi hj i]
  inv_mem' := by intro a ha hi hj i; rw [map_inv, ha hi hj i]

private theorem subgroup_pair_fibre {N : Type} [CommGroup N] [Finite N] (H : Subgroup N) (f g : N →* N) (u v : N) :
    Nat.card {b : N // b ∈ H ∧ f b = u ∧ g b = v} ≤ Nat.card {b : N // b ∈ H ∧ f b = 1 ∧ g b = 1} := by
  classical
  let T := {b : N // b ∈ H ∧ f b = u ∧ g b = v}
  by_cases h : Nonempty T
  · let b := h.some
    let move (c : T) : {x : N // x ∈ H ∧ f x = 1 ∧ g x = 1} :=
      ⟨c.val / b.val, H.div_mem c.property.1 b.property.1, by
        simp [map_div,c.property.2.1,b.property.2.1,c.property.2.2,b.property.2.2]⟩
    exact Nat.card_le_card_of_injective move (fun x y he => Subtype.ext (div_left_inj.mp (congrArg Subtype.val he)))
  · let _ : IsEmpty T := not_nonempty_iff.mp h
    exact (show Nat.card T = 0 from Nat.card_of_isEmpty).le.trans (Nat.zero_le _)

/-- Once the square representatives are fixed, both norm values of each swap are determined. -/
theorem gWith_rankFiveAbelianActionChart_passive_norm_pair_le {N : Type} [CommGroup N] [Finite N]
    (α : Fin 5 → MulAut N) (A : Fin 5 → Set N)
    (hnorm : ∀ i a, MulAut.conj a = α i ^ 2 → α i a = a →
      ∃ z : center N, (z : N) * α i (z : N) * a ∈ A i) (n : ℕ) :
    gWith (RankFiveAbelianActionChart α) n ≤
      (∏ i, Nat.card (A i)) * ∏ p : ElementarySwapPosition (Fin 5),
        Nat.card {b : N // b ∈ rankFivePassiveSwapGroup α p ∧
        rankFiveAbelianNorm (α p.val.1) b = 1 ∧ rankFiveAbelianNorm (α p.val.2) b = 1} := by
  classical
  let T := (i : Fin 5) → A i
  let _ : Fintype T := Fintype.ofFinite T
  let C (a : T) (P : FiniteGrp.{0}) := ∃ (S : GroupExtension N P Q) (x : Fin 5 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧ (∀ i, S.conjAct (x i) = α i) ∧
      ∀ i, x i ^ 2 = S.inl (a i).val
  have cover := Higman.gWith_le_sum_of_order_cover C (P := RankFiveAbelianActionChart α) (n := n) (by
    rintro P _ ⟨S,x,hbij,hact⟩
    choose y hy hact' a ha using fun i => exists_elementaryExtension_lift_with_normalized_square S (x i) (α i)
      (hact i) (rankFiveInversionBinaryQuotient_square _) (A i) (hnorm i)
    exact ⟨a,S,y,elementaryExtensionWord_bijective_congr S x y hy hbij,hact',ha⟩)
  let budget := ∏ p : ElementarySwapPosition (Fin 5),
    Nat.card {b : N // b ∈ rankFivePassiveSwapGroup α p ∧
        rankFiveAbelianNorm (α p.val.1) b = 1 ∧ rankFiveAbelianNorm (α p.val.2) b = 1}
  have bound (a : T) : gWith (C a) n ≤ budget := by
    let B (p : ElementarySwapPosition (Fin 5)) : Set N := {b | b ∈ rankFivePassiveSwapGroup α p ∧
      rankFiveAbelianNorm (α p.val.1) b = α p.val.2 (a p.val.1).val / (a p.val.1).val ∧
      rankFiveAbelianNorm (α p.val.2) b = (α p.val.1 (a p.val.2).val / (a p.val.2).val)⁻¹}
    have hc := gWith_elementary_extension_chart_le (Q := Q) (C a) n α
      (fun i => ({(a i).val} : Set N)) B (by
        rintro P _ ⟨S,x,hx,hact,hsq⟩
        refine ⟨S,x,hx,hact,fun i => ⟨⟨(a i).val, rfl⟩,hsq i⟩,fun p => ?_⟩
        let i := p.val.1
        let j := p.val.2
        obtain ⟨b,hb⟩ := chart_swap S (x i) (x j)
        have hf := frattini_extension_swap_norm S (x i) (x j) _ b (hsq i) hb
        have hback : x i * x j = S.inl b⁻¹ * (x j * x i) := by rw [hb,map_inv,inv_mul_cancel_left]
        have hg := frattini_extension_swap_norm S (x j) (x i) _ b⁻¹ (hsq j) hback
        rw [hact,hact] at hf hg
        refine ⟨⟨b,?_,?_,?_⟩,hb⟩
        · intro hi hj k
          rw [← hact k]
          exact fixed_swap_of_passive_lifts S (x k) (x i) (x j)
            ((hact i).trans hi) ((hact j).trans hj) b hb
        · exact eq_div_iff_mul_eq'.mpr hf.symm
        · apply inv_injective
          rw [inv_inv, ← map_inv]
          exact eq_div_iff_mul_eq'.mpr hg.symm)
    simp only [Nat.card_unique, prod_const_one, one_mul] at hc
    exact hc.trans (Finset.prod_le_prod fun p _ => subgroup_pair_fibre _ _ _ _ _)
  calc
    _ ≤ _ := cover
    _ ≤ ∑ _a : T, budget := sum_le_sum fun a _ => bound a
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,Nat.card_pi]; rfl

end Erdos1160

/-- info: 'Erdos1160.gWith_rankFiveAbelianActionChart_passive_norm_pair_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_rankFiveAbelianActionChart_passive_norm_pair_le
