module

public import Erdos1160.HigmanCommonInputThirdLayerChart
public import Erdos1160.HigmanRankOneResidualCount

/-!
# Counting central third-layer charts with common input
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private abbrev Omitted {d k : ℕ} (t : ℕ) (u : Idx d × Fin k) : Prop :=
  (u.1.val.1 < u.1.val.2 ∧ 0 < u.1.val.1.val) ∧ u.2.val < t

private theorem card_omitted {d k t : ℕ} (hk : t ≤ k) :
    Fintype.card {u : Idx d × Fin k // Omitted t u} = t * (d - 1).choose 2 := by
  let e : {u : Idx d × Fin k // Omitted t u} ≃ RankOneHPair d × Fin t :=
    { toFun := fun u => (⟨u.val.1, u.property.1⟩, ⟨u.val.2.val, u.property.2⟩)
      invFun := fun u => ⟨(u.1.val, ⟨u.2.val, u.2.isLt.trans_le hk⟩), u.1.property, u.2.isLt⟩
      left_inv := fun u => Subtype.ext (Prod.ext rfl (Fin.ext rfl))
      right_inv := fun u => Prod.ext (Subtype.ext rfl) (Fin.ext rfl) }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, card_rankOneHPair, Nat.mul_comm]

private abbrev CommonInputThirdLayerCode (d k t : ℕ) :=
  ({u : Idx d × Fin k // ¬ Omitted t u} → ZMod 2) ×
    (Idx d → Fin t → ZMod 2) × (Fin k → Fin t → ZMod 2) × (Fin t → Fin t → ZMod 2)

private theorem card_commonInputThirdLayerCode {d k t : ℕ} (hk : t ≤ k) :
    let D := d * (d + 1) / 2
    Nat.card (CommonInputThirdLayerCode d k t) ≤
      2 ^ (k * D - t * (d - 1).choose 2 + t * D + t * k + t * t) := by
  let D := d * (d + 1) / 2
  let Y := {u : Idx d × Fin k // ¬ Omitted t u}
  have hY : Nat.card Y = k * D - t * (d - 1).choose 2 := by
    rw [Nat.card_eq_fintype_card, show Fintype.card Y = Fintype.card (Idx d × Fin k) -
      Fintype.card {u : Idx d × Fin k // Omitted t u} from Fintype.card_subtype_compl (Omitted t),
      card_omitted hk, Fintype.card_prod, Fintype.card_fin, card_idx, Nat.mul_comm]
  dsimp only
  calc
    _ = 2 ^ Nat.card Y * ((2 ^ t) ^ D * ((2 ^ t) ^ k * ((2 ^ t) ^ t))) := by
      simp only [CommonInputThirdLayerCode, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
        Nat.card_eq_fintype_card (α := Idx d), card_idx, Y, D]
    _ ≤ _ := by
      simp only [hY, ← pow_mul, ← pow_add]
      apply Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      change k * D - t * (d - 1).choose 2 + (t * D + (t * k + t * t)) ≤
        k * D - t * (d - 1).choose 2 + t * D + t * k + t * t
      omega

/-- The strict commutators omit the first `t` coefficient coordinates.
The supported mixed action contributes at most `t * t` bits. -/
theorem gWith_commonInputThirdLayerChart_le {d k t : ℕ} (hd : 1 ≤ d) (hk : t ≤ k) :
    let D := d * (d + 1) / 2
    gWith (HasCommonInputThirdLayerChart d t hk) (2 ^ ((t + k) + d)) ≤
      2 ^ (k * D - t * (d - 1).choose 2 + t * D + t * k + t * t) := by
  dsimp only
  let X := {c : CentralThirdLayerRelatorData d k t // CommonInputThirdLayerRelators hk c}
  let i₀ : Fin d := ⟨0, hd⟩
  let e (c : X) : CommonInputThirdLayerCode d k t :=
    (fun u => (c.val.coeff u.val.1).1 u.val.2, (fun p => (c.val.coeff p).2), c.val.lowerSquare,
      fun j s => c.val.action i₀ (Fin.castLE hk j) s)
  have he : Function.Injective e := by
    intro a b h
    apply Subtype.ext
    have hc : a.val.coeff = b.val.coeff := by
      funext p
      apply Prod.ext
      · funext j
        by_cases hp : Omitted t (p, j)
        · let s : Fin t := ⟨j.val, hp.2⟩
          exact (a.property.1 ⟨p, hp.1⟩ s).trans (b.property.1 ⟨p, hp.1⟩ s).symm
        · exact congrArg (fun u : CommonInputThirdLayerCode d k t => u.1 ⟨(p, j), hp⟩) h
      · exact congrArg (fun u : CommonInputThirdLayerCode d k t => u.2.1 p) h
    have hlow := congrArg (fun u : CommonInputThirdLayerCode d k t => u.2.2.1) h
    have ha : a.val.action = b.val.action := by
      funext i j s
      by_cases hz : 0 < i.val ∨ t ≤ j.val
      · exact (a.property.2 i j s hz).trans (b.property.2 i j s hz).symm
      · have hi : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
        let j' : Fin t := ⟨j.val, by omega⟩
        have hj' : Fin.castLE hk j' = j := Fin.ext rfl
        have hh := congrArg (fun u : CommonInputThirdLayerCode d k t => u.2.2.2 j' s) h
        change a.val.action i₀ (Fin.castLE hk j') s = b.val.action i₀ (Fin.castLE hk j') s at hh
        rw [hi, ← hj']
        exact hh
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
  exact (gWith_centralThirdLayerChart_le (CommonInputThirdLayerRelators hk)).trans
    ((Nat.card_le_card_of_injective e he).trans (card_commonInputThirdLayerCode hk))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_commonInputThirdLayerChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_commonInputThirdLayerChart_le
