module

public import Erdos1160.HigmanNoncentralEightRankTwoReconstruction

import all Erdos1160.HigmanNoncentralThirdLayerEightFullActionCount
import all Erdos1160.HigmanNoncentralThirdLayerEightAbelianCount
import Erdos1160.HigmanCount
import Erdos1160.HigmanRankOneResidualCount

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- A rank-two full-action chart with one bottom bit recovered on each strict inner pair. -/
def FullActionRankTwoNoncentralEightRelators {d k : ℕ} (s : ℕ)
    (c : NoncentralEightRelatorData d k) : Prop :=
  FullActionNonabelianNoncentralEightRelators 1 s c ∧
    ∀ q : FullActionEightStrictPair d, (c.coeff q.val).2 1 = rankTwoEightStrictBit c q

/-- Groups with a rank-two chart of the prescribed mixed rank. -/
def HasFullActionRankTwoNoncentralEightChart (d k s : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : NoncentralEightRelatorData d k,
    FullActionRankTwoNoncentralEightRelators s c ∧ Nonempty (NoncentralEightChart c G)

private abbrev RankTwoOmittedEightBottom {d : ℕ} (q : Idx d × Fin 3) : Prop :=
  q.1.val.1 < q.1.val.2 ∧ 2 ≤ q.1.val.1.val ∧ q.2 = 1

private abbrev RankTwoEightCode (d k : ℕ) :=
  ({q : Idx d × Fin k // ¬ UpperOmitted 1 q} → ZMod 2) ×
    ({q : Idx d × Fin 3 // ¬ RankTwoOmittedEightBottom q} → ZMod 2) ×
    ({q : Fin d × Fin k // ¬ MixedOmitted 1 q} → Fin 3 → ZMod 2) ×
    (Fin k → Fin 3 → ZMod 2) × (Fin 2 → ZMod 2)

private def rankTwoEightCode {d k : ℕ} (c : NoncentralEightRelatorData d k) : RankTwoEightCode d k :=
  (fun q => (c.coeff q.val.1).1 q.val.2, fun q => (c.coeff q.val.1).2 q.val.2,
    fun q => c.action q.val.1 q.val.2, c.lowerSquare, c.baseSquare)

private theorem rankTwoEightCode_injective {d k s : ℕ} :
    Function.Injective (fun c : {c : NoncentralEightRelatorData d k //
      FullActionRankTwoNoncentralEightRelators s c} => rankTwoEightCode c.val) := by
  intro a b h
  have hu := congrArg (fun c : RankTwoEightCode d k => c.1) h
  have hbase := congrArg (fun c : RankTwoEightCode d k => c.2.1) h
  have hmixed := congrArg (fun c : RankTwoEightCode d k => c.2.2.1) h
  have hsq := congrArg (fun c : RankTwoEightCode d k => c.2.2.2.1) h
  have hzsq : a.val.baseSquare = b.val.baseSquare :=
    congrArg (fun c : RankTwoEightCode d k => c.2.2.2.2) h
  have hcoeff (q : Idx d) : (a.val.coeff q).1 = (b.val.coeff q).1 := by
    funext j
    by_cases hj : UpperOmitted 1 (q, j)
    · exact (a.property.1.2.2.1 q j hj.1 hj.2).trans (b.property.1.2.2.1 q j hj.1 hj.2).symm
    · exact congrFun hu ⟨(q, j), hj⟩
  have hact : a.val.action = b.val.action := by
    funext i j l
    by_cases hj : MixedOmitted 1 (i, j)
    · exact (a.property.1.2.2.2 i j l hj.1 hj.2).trans (b.property.1.2.2.2 i j l hj.1 hj.2).symm
    · exact congrFun (congrFun hmixed ⟨(i, j), hj⟩) l
  have hbottom (q : Idx d) (j : Fin 3) : (a.val.coeff q).2 j = (b.val.coeff q).2 j := by
    by_cases hj : RankTwoOmittedEightBottom (q, j)
    · let p : FullActionEightStrictPair d := ⟨q, hj.1, hj.2.1⟩
      have he : j = 1 := hj.2.2
      subst j
      have ht : rankTwoEightStrictBit a.val p = rankTwoEightStrictBit b.val p := by
        simp only [rankTwoEightStrictBit, eightMixedExponent, eightStrictCorrection, hcoeff, hact, hzsq]
      exact (a.property.2 p).trans (ht.trans (b.property.2 p).symm)
    · exact congrFun hbase ⟨(q, j), hj⟩
  have hcode : fullActionChartCode (p := 1) a.val = fullActionChartCode (p := 1) b.val :=
    Prod.ext hu (Prod.ext (funext fun q => funext (hbottom q)) (Prod.ext hmixed (Prod.ext hsq hzsq)))
  have he := fullActionChartCode_injective (a₁ := ⟨a.val, a.property.1⟩) (a₂ := ⟨b.val, b.property.1⟩) hcode
  have hv := congrArg (fun t : {c : NoncentralEightRelatorData d k //
    FullActionNonabelianNoncentralEightRelators 1 s c} => t.val) he
  exact Subtype.ext hv

private theorem card_rankTwoOmittedEightBottom {d : ℕ} (hd : 2 ≤ d) :
    Nat.card {q : Idx d × Fin 3 // RankTwoOmittedEightBottom q} = (d - 2).choose 2 := by
  let e : {q : Idx d × Fin 3 // RankTwoOmittedEightBottom q} ≃ FullActionEightStrictPair d :=
    { toFun := fun q => ⟨q.val.1, q.property.1, q.property.2.1⟩
      invFun := fun q => ⟨(q.val, 1), q.property.1, q.property.2, rfl⟩
      left_inv := fun q => Subtype.ext (Prod.ext rfl q.property.2.2.symm)
      right_inv := fun _ => Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_congr (eightStrictPairEquivRankOne hd),
    Nat.card_eq_fintype_card, card_rankOneHPair, Nat.sub_sub]

/-- The chart count saves one bottom bit for each strict pair in the centralizer. -/
theorem gWith_fullActionRankTwoNoncentralEightChart_le {d k s : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    gWith (HasFullActionRankTwoNoncentralEightChart d k s) (2 ^ ((3 + k) + d)) ≤
      2 ^ ((k + 3) * (d * (d + 1) / 2) + 3 * k + 2 + 3 * (2 * k + (d - 2) * 2) -
        (2 * ((d - 2) * (d - 1) / 2) + (d - 2).choose 2)) := by
  let X := {c : NoncentralEightRelatorData d k // FullActionRankTwoNoncentralEightRelators s c}
  let D := d * (d + 1) / 2
  let S := 2 * ((d - 2) * (d - 1) / 2)
  let T := (d - 2).choose 2
  let A := 2 * k + (d - 2) * 2
  let F (c : X) := rankTwoEightCode c.val
  have hF : Function.Injective F := rankTwoEightCode_injective
  let _ : Finite X := Finite.of_injective F hF
  have hU : Nat.card {q : Idx d × Fin k // UpperOmitted 1 q} = S := by
    simpa only [Nat.mul_one, S] using card_upperOmitted hd (p := 1) hk
  have hS : S ≤ D * k := by
    have h := Finite.card_subtype_le (UpperOmitted (d := d) (k := k) 1)
    rw [hU, Nat.card_prod, Nat.card_eq_fintype_card (α := Idx d), card_idx, Nat.card_fin] at h
    exact h
  have hupper : Nat.card {q : Idx d × Fin k // ¬ UpperOmitted 1 q} = D * k - S := by
    rw [card_subtype_complement, hU, Nat.card_prod,
      Nat.card_eq_fintype_card (α := Idx d), card_idx, Nat.card_fin]
  have hT : T ≤ D * 3 := by
    have h := Finite.card_subtype_le (RankTwoOmittedEightBottom (d := d))
    rw [card_rankTwoOmittedEightBottom hd, Nat.card_prod, Nat.card_eq_fintype_card (α := Idx d),
      card_idx, Nat.card_fin] at h
    exact h
  have hbottom : Nat.card {q : Idx d × Fin 3 // ¬ RankTwoOmittedEightBottom q} = D * 3 - T := by
    rw [card_subtype_complement, card_rankTwoOmittedEightBottom hd, Nat.card_prod, Nat.card_fin,
      Nat.card_eq_fintype_card (α := Idx d), card_idx]
  have hA : Nat.card {q : Fin d × Fin k // ¬ MixedOmitted 1 q} = A := by
    simpa only [Nat.mul_one, A] using card_mixedRetained hd (p := 1) hk
  calc
    _ ≤ Nat.card X := gWith_noncentralEightChart_le (FullActionRankTwoNoncentralEightRelators s)
    _ ≤ Nat.card (RankTwoEightCode d k) := Nat.card_le_card_of_injective F hF
    _ = 2 ^ (D * k - S) * (2 ^ (D * 3 - T) * ((2 ^ 3) ^ A * ((2 ^ 3) ^ k * 2 ^ 2))) := by
      simp only [RankTwoEightCode, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
        hupper, hbottom, hA]
    _ = _ := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      change D * k - S + (D * 3 - T + (3 * A + (3 * k + 2))) =
        (k + 3) * D + 3 * k + 2 + 3 * A - (S + T)
      rw [Nat.add_mul k 3 D, Nat.mul_comm k D, Nat.mul_comm 3 D]
      omega

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_fullActionRankTwoNoncentralEightChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_fullActionRankTwoNoncentralEightChart_le
