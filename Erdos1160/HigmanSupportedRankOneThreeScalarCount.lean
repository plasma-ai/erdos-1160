module

public import Erdos1160.HigmanCentralThirdLayerChart
public import Erdos1160.HigmanRankOneResidualCount

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Two coefficient coordinates vanish on the strict hyperplane pairs.
The three actions share the first upper coordinate and use at most three lower coordinates. -/
def SupportedRankOneThreeScalarRelators {d k : ℕ} (hk : 2 ≤ k)
    (c : CentralThirdLayerRelatorData d k 3) : Prop :=
  (∀ (p : RankOneHPair d) (s : Fin 2), (c.coeff p.val).1 (Fin.castLE hk s) = 0) ∧
    ∀ (i : Fin d) (j : Fin k) (s : Fin 3), 0 < i.val ∨ 3 ≤ j.val → c.action i j s = 0

/-- Actual groups with these normalized three-scalar relators. -/
def HasSupportedRankOneThreeScalarChart {k : ℕ} (d : ℕ) (hk : 2 ≤ k) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : CentralThirdLayerRelatorData d k 3,
    SupportedRankOneThreeScalarRelators hk c ∧ Nonempty (CentralThirdLayerChart c G)

private abbrev Omitted {d k : ℕ} (u : Idx d × Fin k) : Prop :=
  (u.1.val.1 < u.1.val.2 ∧ 0 < u.1.val.1.val) ∧ u.2.val < 2

private theorem card_omitted {d k : ℕ} (hk : 2 ≤ k) :
    Fintype.card {u : Idx d × Fin k // Omitted u} = 2 * (d - 1).choose 2 := by
  let e : {u : Idx d × Fin k // Omitted u} ≃ RankOneHPair d × Fin 2 :=
    { toFun := fun u => (⟨u.val.1, u.property.1⟩, ⟨u.val.2.val, u.property.2⟩)
      invFun := fun u => ⟨(u.1.val, ⟨u.2.val, u.2.isLt.trans_le hk⟩), u.1.property, u.2.isLt⟩
      left_inv := fun u => Subtype.ext (Prod.ext rfl (Fin.ext rfl))
      right_inv := fun u => Prod.ext (Subtype.ext rfl) (Fin.ext rfl) }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, card_rankOneHPair, Nat.mul_comm]

private abbrev SupportedRankOneCode (d k : ℕ) :=
  ({u : Idx d × Fin k // ¬ Omitted u} → ZMod 2) ×
    (Idx d → Fin 3 → ZMod 2) × (Fin k → Fin 3 → ZMod 2) × (Fin 3 → Fin 3 → ZMod 2)

private theorem card_supportedRankOneCode {d k : ℕ} (hk : 2 ≤ k) :
    let D := d * (d + 1) / 2
    Nat.card (SupportedRankOneCode d k) ≤
      2 ^ (k * D - 2 * (d - 1).choose 2 + 3 * D + 3 * k + 9) := by
  let D := d * (d + 1) / 2
  let Y := {u : Idx d × Fin k // ¬ Omitted u}
  have hY : Nat.card Y = k * D - 2 * (d - 1).choose 2 := by
    rw [Nat.card_eq_fintype_card, show Fintype.card Y = Fintype.card (Idx d × Fin k) -
      Fintype.card {u : Idx d × Fin k // Omitted u} from Fintype.card_subtype_compl Omitted,
      card_omitted hk, Fintype.card_prod, Fintype.card_fin, card_idx, Nat.mul_comm]
  dsimp only
  calc
    _ = 2 ^ Nat.card Y * ((2 ^ 3) ^ D * ((2 ^ 3) ^ k * ((2 ^ 3) ^ 3))) := by
      simp only [SupportedRankOneCode, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
        Nat.card_eq_fintype_card (α := Idx d), card_idx, Y, D]
    _ ≤ _ := by
      simp only [hY, ← pow_mul, ← pow_add]
      apply Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      change k * D - 2 * (d - 1).choose 2 + (3 * D + (3 * k + 3 * 3)) ≤
        k * D - 2 * (d - 1).choose 2 + 3 * D + 3 * k + 9
      omega

/-- The two omitted coefficient coordinates retain their exact savings,
and the normalized actions contribute at most nine bits. -/
theorem gWith_supportedRankOneThreeScalarChart_le {d k : ℕ} (hd : 1 ≤ d) (hk : 2 ≤ k) :
    let D := d * (d + 1) / 2
    gWith (HasSupportedRankOneThreeScalarChart d hk) (2 ^ ((3 + k) + d)) ≤
      2 ^ (k * D - 2 * (d - 1).choose 2 + 3 * D + 3 * k + 9) := by
  dsimp only
  let X := {c : CentralThirdLayerRelatorData d k 3 // SupportedRankOneThreeScalarRelators hk c}
  let i₀ : Fin d := ⟨0, hd⟩
  let e (c : X) : SupportedRankOneCode d k :=
    (fun u => (c.val.coeff u.val.1).1 u.val.2, (fun p => (c.val.coeff p).2), c.val.lowerSquare,
      fun j s => if hj : j.val < k then c.val.action i₀ ⟨j.val, hj⟩ s else 0)
  have he : Function.Injective e := by
    intro a b h
    apply Subtype.ext
    have hc : a.val.coeff = b.val.coeff := by
      funext p
      apply Prod.ext
      · funext j
        by_cases hp : Omitted (p, j)
        · let s : Fin 2 := ⟨j.val, hp.2⟩
          exact (a.property.1 ⟨p, hp.1⟩ s).trans (b.property.1 ⟨p, hp.1⟩ s).symm
        · exact congrArg (fun t : SupportedRankOneCode d k => t.1 ⟨(p, j), hp⟩) h
      · exact congrArg (fun t : SupportedRankOneCode d k => t.2.1 p) h
    have hlow := congrArg (fun t : SupportedRankOneCode d k => t.2.2.1) h
    have ha : a.val.action = b.val.action := by
      funext i j s
      by_cases hz : 0 < i.val ∨ 3 ≤ j.val
      · exact (a.property.2 i j s hz).trans (b.property.2 i j s hz).symm
      · have hi : i = i₀ := Fin.ext (by dsimp [i₀]; omega)
        have hj : j.val < 3 := by omega
        let j' : Fin 3 := ⟨j.val, hj⟩
        have hh := congrArg (fun t : SupportedRankOneCode d k => t.2.2.2 j' s) h
        rw [hi]
        simpa only [e, j', dite_eq_left j.isLt] using hh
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
  exact (gWith_centralThirdLayerChart_le (SupportedRankOneThreeScalarRelators hk)).trans
    ((Nat.card_le_card_of_injective e he).trans (card_supportedRankOneCode hk))

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_supportedRankOneThreeScalarChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_supportedRankOneThreeScalarChart_le
