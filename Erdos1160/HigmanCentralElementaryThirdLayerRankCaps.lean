module

public import Erdos1160.HigmanCentralElementaryThirdLayerCappedChart
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160.Higman

/-- The chart exponent when each additional scalar array factors through
an `r`-dimensional binary space. -/
def centralElementaryThirdLayerRankCappedExponent (t r d k : ℕ) : ℕ :=
  (k + (t + 1)) * (d * (d + 1) / 2) + (t + 1) * k + t * r * (d + k) -
    (d.choose 3 - (d - r).choose 3)

private abbrev RankCappedFirstScalarCode {d k r : ℕ} (t : ℕ) (hk : r ≤ k) :=
  (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker ×
    (Idx d → Fin (t + 1) → ZMod 2) × (Fin k → Fin (t + 1) → ZMod 2) ×
      (Fin t → {A : Fin d → Fin k → ZMod 2 // HasBinaryArrayRankAtMost r A})

private theorem card_rankCappedFirstScalarCode_le_of_action_bound {d k r t a : ℕ}
    (hd : r ≤ d) (hk : r ≤ k)
    (hA : Nat.card (Fin t → {A : Fin d → Fin k → ZMod 2 // HasBinaryArrayRankAtMost r A}) ≤ 2 ^ a) :
    Nat.card (RankCappedFirstScalarCode (d := d) t hk) ≤
      2 ^ ((k + (t + 1)) * (d * (d + 1) / 2) + (t + 1) * k + a -
        (d.choose 3 - (d - r).choose 3)) := by
  let D := d * (d + 1) / 2
  let S := d.choose 3 - (d - r).choose 3
  let A := {A : Fin d → Fin k → ZMod 2 // HasBinaryArrayRankAtMost r A}
  have hS : S ≤ k * D := by
    have h := finrank_ker_diagonalJacobi_add_choose hd hk
    dsimp only [S, D]
    omega
  calc
    _ = 2 ^ (k * D - S) * ((2 ^ (t + 1)) ^ D * ((2 ^ (t + 1)) ^ k * Nat.card (Fin t → A))) := by
      rw [show RankCappedFirstScalarCode (d := d) t hk =
        ((jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker ×
          (Idx d → Fin (t + 1) → ZMod 2) × (Fin k → Fin (t + 1) → ZMod 2) × (Fin t → A)) from rfl]
      rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, card_ker_diagonalJacobi hd hk]
      simp only [Nat.card_fun, Nat.card_fin, Nat.card_zmod,
        Nat.card_eq_fintype_card (α := Idx d), card_idx, D, S]
    _ ≤ 2 ^ (k * D - S) * ((2 ^ (t + 1)) ^ D * ((2 ^ (t + 1)) ^ k * 2 ^ a)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hA))
    _ = _ := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      change k * D - S + ((t + 1) * D + ((t + 1) * k + a)) =
        (k + (t + 1)) * D + (t + 1) * k + a - S
      rw [Nat.add_mul k (t + 1) D]
      omega

/-- A bound on the joint action arrays combines with the first Jacobi kernel. -/
theorem gWith_rankCappedFirstScalarChart_le_of_action_bound {d k r t a : ℕ}
    (hd : r ≤ d) (hk : r ≤ k)
    (hA : Nat.card (Fin t → {A : Fin d → Fin k → ZMod 2 // HasBinaryArrayRankAtMost r A}) ≤ 2 ^ a) :
    gWith (HasCappedFirstScalarChart d t hk) (2 ^ (((t + 1) + k) + d)) ≤
      2 ^ ((k + (t + 1)) * (d * (d + 1) / 2) + (t + 1) * k + a -
        (d.choose 3 - (d - r).choose 3)) := by
  let X := {c : CentralThirdLayerRelatorData d k (t + 1) // CappedFirstScalarRelators hk c}
  let encode (c : X) : RankCappedFirstScalarCode (d := d) t hk :=
    (⟨fun p => (c.val.coeff p).1, c.property.1.2⟩, (fun p => (c.val.coeff p).2),
      c.val.lowerSquare, fun s => ⟨fun i j => c.val.action i j s.succ, c.property.2 s⟩)
  have hencode : Function.Injective encode := by
    intro a b hab
    apply Subtype.ext
    have hfst := congrArg (fun c : RankCappedFirstScalarCode (d := d) t hk => c.1.val) hab
    have hsnd := congrArg (fun c : RankCappedFirstScalarCode (d := d) t hk => c.2.1) hab
    have hlow := congrArg (fun c : RankCappedFirstScalarCode (d := d) t hk => c.2.2.1) hab
    have hfree := congrArg (fun c : RankCappedFirstScalarCode (d := d) t hk => c.2.2.2) hab
    have hc : a.val.coeff = b.val.coeff :=
      funext fun p => Prod.ext (congrFun hfst p) (congrFun hsnd p)
    have ha : a.val.action = b.val.action := by
      funext i j l
      refine Fin.cases ?_ (fun s => ?_) l
      · exact (a.property.1.1 i j).trans (b.property.1.1 i j).symm
      · exact congrArg
          (fun A : Fin t → {A : Fin d → Fin k → ZMod 2 // HasBinaryArrayRankAtMost r A} =>
            (A s).val i j) hfree
    cases a with
    | mk a ha' =>
      cases b with
      | mk b hb' =>
        cases a
        cases b
        simp only at hc hlow ha
        cases hc
        cases hlow
        cases ha
        rfl
  calc
    _ ≤ Nat.card X := gWith_centralThirdLayerChart_le (CappedFirstScalarRelators hk)
    _ ≤ Nat.card (RankCappedFirstScalarCode (d := d) t hk) := Nat.card_le_card_of_injective encode hencode
    _ ≤ _ := card_rankCappedFirstScalarCode_le_of_action_bound hd hk hA

/-- Rank-capped actions and the first Jacobi kernel bound the number of charts. -/
theorem gWith_rankCappedFirstScalarChart_le {d k r t : ℕ} (hd : r ≤ d) (hk : r ≤ k) :
    gWith (HasCappedFirstScalarChart d t hk) (2 ^ (((t + 1) + k) + d)) ≤
      2 ^ centralElementaryThirdLayerRankCappedExponent t r d k := by
  apply gWith_rankCappedFirstScalarChart_le_of_action_bound hd hk
  rw [Nat.card_fun, Nat.card_fin, Nat.mul_assoc, Nat.mul_comm t, pow_mul]
  exact Nat.pow_le_pow_left (card_binaryRankBoundedArray_le r d k) t

/-- A uniform capped profile bound for any specified interval of maximum ranks. -/
theorem gWith_centralElementaryThirdLayerMaximumScalarRank_le_of_profile_bound {t q b : ℕ} (n E : ℕ)
    (hE : ∀ d k r : ℕ, d + k + (t + 1) = n → q ≤ r → r ≤ b → r ≤ d → r ≤ k →
      centralElementaryThirdLayerRankCappedExponent t r d k ≤ E) :
    gWith (fun G => ∃ r, q ≤ r ∧ r ≤ b ∧ HasCentralElementaryThirdLayerMaximumScalarRank t r G) (2 ^ n) ≤
      (n + 1) ^ 2 * 2 ^ E := by
  classical
  let I := {i : Fin (n + 1) × Fin (n + 1) //
    q ≤ i.2.val ∧ i.2.val ≤ b ∧ i.2.val ≤ i.1.val ∧ i.1.val + i.2.val + (t + 1) ≤ n}
  let Q (i : I) := HasCappedFirstScalarChart (k := n - i.val.1.val - (t + 1)) (r := i.val.2.val)
    i.val.1.val t (by have := i.property.2.2.2; omega)
  have hI : Fintype.card I ≤ (n + 1) ^ 2 := by
    refine (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq ?_
    simp [pow_two]
  have hfixed (i : I) : gWith (Q i) (2 ^ n) ≤ 2 ^ E := by
    let d := i.val.1.val
    let k := n - d - (t + 1)
    have hrd : i.val.2.val ≤ d := i.property.2.2.1
    have hrk : i.val.2.val ≤ k := by have := i.property.2.2.2; dsimp [k, d]; omega
    have hdk : d + k + (t + 1) = n := by have := i.property.2.2.2; dsimp [k, d]; omega
    have horder : ((t + 1) + k) + d = n := by omega
    have h := gWith_rankCappedFirstScalarChart_le (t := t) hrd hrk
    rw [horder] at h
    exact h.trans (Nat.pow_le_pow_right (by decide) (hE d k _ hdk i.property.1 i.property.2.1 hrd hrk))
  calc
    _ ≤ ∑ i : I, gWith (Q i) (2 ^ n) := by
      apply gWith_le_sum_of_order_cover Q
      rintro G hG ⟨r, hr, hb, h⟩
      obtain ⟨d, k, hdk, _, hrd, hrk, hchart⟩ := centralElementaryThirdLayer_cappedChart_cover hG h
      let i : I := ⟨(⟨d, by omega⟩, ⟨r, by omega⟩), hr, hb, hrd, by
        change d + r + (t + 1) ≤ n
        omega⟩
      have he : k = n - d - (t + 1) := by omega
      subst k
      exact ⟨i, by simpa only [Q, i] using hchart⟩
    _ ≤ ∑ _i : I, 2 ^ E := Finset.sum_le_sum fun i _ => hfixed i
    _ = Fintype.card I * 2 ^ E := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hI

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_centralElementaryThirdLayerMaximumScalarRank_le_of_profile_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_centralElementaryThirdLayerMaximumScalarRank_le_of_profile_bound
