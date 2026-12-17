module

public import Erdos1160.HigmanCentralThirdLayerChart
public import Erdos1160.HigmanRankOneResidualCount

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The third-layer action has one active entry. The first pivot coordinate
vanishes on the strict hyperplane pairs and the second vanishes on every
strict pair. -/
def LineFourRelators {d k : ℕ} (hk : 2 ≤ k) (c : CentralThirdLayerRelatorData d k 2) : Prop :=
  (∀ i j s, c.action i j s = if i.val = 0 ∧ j.val = 0 ∧ s.val = 0 then 1 else 0) ∧
    (∀ p : RankOneHPair d, (c.coeff p.val).1 ⟨0, by omega⟩ = 0) ∧
    (∀ p : Idx d, p.val.1 < p.val.2 → (c.coeff p).1 ⟨1, by omega⟩ = 0)

/-- Groups admitting a chart with the action image a fixed nonzero line. -/
def HasLineFourChart {k : ℕ} (d : ℕ) (hk : 2 ≤ k) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : CentralThirdLayerRelatorData d k 2,
    LineFourRelators hk c ∧ Nonempty (CentralThirdLayerChart c G)

private abbrev LineStrictPair (d : ℕ) := {p : Idx d // p.val.1 < p.val.2}

private abbrev LineOmitted {d k : ℕ} (u : Idx d × Fin k) : Prop :=
  ((u.1.val.1 < u.1.val.2 ∧ 0 < u.1.val.1.val) ∧ u.2.val = 0) ∨
    (u.1.val.1 < u.1.val.2 ∧ u.2.val = 1)

private abbrev LineFourCode (d k : ℕ) :=
  ({u : Idx d × Fin k // ¬ LineOmitted u} → ZMod 2) ×
    (Idx d → Fin 2 → ZMod 2) × (Fin k → Fin 2 → ZMod 2)

private theorem card_lineStrictPair (d : ℕ) :
    Fintype.card (LineStrictPair d) = d.choose 2 := by
  let up (p : LineStrictPair d) : Fin (d + 1) × Fin (d + 1) :=
    (p.val.val.1.succ, p.val.val.2.succ)
  have hup (p : LineStrictPair d) : (up p).1 < (up p).2 := Fin.succ_lt_succ_iff.mpr p.property
  let down (i : Fin (d + 1)) (hi : 0 < i.val) : Fin d := ⟨i.val - 1, by have := i.isLt; omega⟩
  let pairDown (p : RankOneHPair (d + 1)) :=
    (down p.val.val.1 p.property.2, down p.val.val.2 (lt_trans p.property.2 p.property.1))
  have hdown (p : RankOneHPair (d + 1)) : (pairDown p).1 < (pairDown p).2 := by
    change p.val.val.1.val - 1 < p.val.val.2.val - 1
    have h : p.val.val.1.val < p.val.val.2.val := p.property.1
    have := p.property.2
    omega
  let e : LineStrictPair d ≃ RankOneHPair (d + 1) :=
    { toFun := fun p => ⟨⟨up p, (hup p).le⟩, hup p, Nat.succ_pos _⟩
      invFun := fun p => ⟨⟨pairDown p, (hdown p).le⟩, hdown p⟩
      left_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext
        (Fin.ext (Nat.add_sub_cancel _ _)) (Fin.ext (Nat.add_sub_cancel _ _))))
      right_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext
        (Fin.ext (Nat.sub_add_cancel p.property.2))
        (Fin.ext (Nat.sub_add_cancel (lt_trans p.property.2 p.property.1))))) }
  rw [Fintype.card_congr e, card_rankOneHPair, Nat.add_sub_cancel]

private theorem card_lineOmitted {d k : ℕ} (hk : 2 ≤ k) :
    Fintype.card {u : Idx d × Fin k // LineOmitted u} = (d - 1).choose 2 + d.choose 2 := by
  let e : {u : Idx d × Fin k // LineOmitted u} ≃ RankOneHPair d ⊕ LineStrictPair d :=
    { toFun := fun u => if h : u.val.2.val = 0 then
        .inl ⟨u.val.1, (u.property.resolve_right fun hr => by omega).1⟩
      else .inr ⟨u.val.1, (u.property.resolve_left fun hl => h hl.2).1⟩
      invFun := Sum.elim
        (fun p => ⟨(p.val, ⟨0, by omega⟩), Or.inl ⟨p.property, rfl⟩⟩)
        (fun p => ⟨(p.val, ⟨1, by omega⟩), Or.inr ⟨p.property, rfl⟩⟩)
      left_inv := by
        intro u
        dsimp only
        split
        · rename_i h
          exact Subtype.ext (Prod.ext rfl (Fin.ext h.symm))
        · rename_i h
          exact Subtype.ext (Prod.ext rfl
            (Fin.ext (u.property.resolve_left (fun hl => h hl.2)).2.symm))
      right_inv := by
        rintro (p | p)
        · exact dite_eq_left rfl
        · exact dite_eq_right (by change (1 : ℕ) ≠ 0; decide) }
  rw [Fintype.card_congr e, Fintype.card_sum, card_rankOneHPair, card_lineStrictPair]

private theorem lineSaving_eq (d : ℕ) (hd : 2 ≤ d) :
    (d - 1).choose 2 + d.choose 2 = (d - 1) ^ 2 := by
  let n := d - 1
  have hs : n + 1 = d := by omega
  have hp := Nat.choose_succ_succ' n 1
  rw [Nat.choose_one_right, hs] at hp
  change d.choose 2 = n + n.choose 2 at hp
  have hm := Nat.choose_succ_right_eq n 1
  rw [Nat.choose_one_right] at hm
  change n.choose 2 * 2 = n * (n - 1) at hm
  have hsum : n * (n - 1) + n = n * n := by
    calc
      _ = n * ((n - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = _ := by rw [show n - 1 + 1 = n by dsimp only [n]; omega]
  change n.choose 2 + d.choose 2 = n ^ 2
  rw [pow_two]
  omega

private theorem card_lineFourCode_le {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    Nat.card (LineFourCode d k) ≤
      2 ^ ((k + 2) * (d * (d + 1) / 2) + 2 * k - (d - 1) ^ 2) := by
  let D := d * (d + 1) / 2
  let S := (d - 1).choose 2 + d.choose 2
  let X := {u : Idx d × Fin k // LineOmitted u}
  let Y := {u : Idx d × Fin k // ¬ LineOmitted u}
  have hY : Fintype.card Y = k * D - S := by
    rw [show Fintype.card Y = Fintype.card (Idx d × Fin k) - Fintype.card X from
      Fintype.card_subtype_compl LineOmitted, card_lineOmitted hk,
      Fintype.card_prod, Fintype.card_fin, card_idx, Nat.mul_comm D k]
  have hS : S ≤ k * D := by
    have h := Fintype.card_le_of_injective (fun p : X => p.val) Subtype.val_injective
    simpa only [X, card_lineOmitted hk, Fintype.card_prod, Fintype.card_fin,
      card_idx, D, S, Nat.mul_comm D k] using h
  calc
    _ = 2 ^ (k * D - S) * ((2 ^ 2) ^ D * (2 ^ 2) ^ k) := by
      simp only [LineFourCode, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin,
        Nat.card_eq_fintype_card (α := Idx d), card_idx]
      change 2 ^ Nat.card Y * ((2 ^ 2) ^ D * (2 ^ 2) ^ k) = _
      rw [Nat.card_eq_fintype_card, hY]
    _ = 2 ^ ((k + 2) * D + 2 * k - S) := by
      simp only [← pow_mul, ← pow_add]
      congr 1
      rw [Nat.add_mul]
      omega
    _ ≤ _ := by
      dsimp only [S]
      rw [lineSaving_eq d hd]

/-- The omitted coordinates save exactly the square of the hyperplane dimension. -/
theorem gWith_lineFourChart_le_strong {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    gWith (HasLineFourChart d hk) (2 ^ ((2 + k) + d)) ≤
      2 ^ ((k + 2) * (d * (d + 1) / 2) + 2 * k - (d - 1) ^ 2) := by
  let X := {c : CentralThirdLayerRelatorData d k 2 // LineFourRelators hk c}
  let e (c : X) : LineFourCode d k :=
    (fun u => (c.val.coeff u.val.1).1 u.val.2, (fun p => (c.val.coeff p).2), c.val.lowerSquare)
  have he : Function.Injective e := by
    intro a b h
    apply Subtype.ext
    have hc : a.val.coeff = b.val.coeff := by
      funext p
      apply Prod.ext
      · funext j
        by_cases hp : LineOmitted (p, j)
        · rcases hp with hp | hp
          · have hj : j = (⟨0, by omega⟩ : Fin k) := Fin.ext hp.2
            rw [hj]
            exact (a.property.2.1 ⟨p, hp.1⟩).trans (b.property.2.1 ⟨p, hp.1⟩).symm
          · have hj : j = (⟨1, by omega⟩ : Fin k) := Fin.ext hp.2
            rw [hj]
            exact (a.property.2.2 p hp.1).trans (b.property.2.2 p hp.1).symm
        · exact congrArg (fun t : LineFourCode d k => t.1 ⟨(p, j), hp⟩) h
      · exact congrArg (fun t : LineFourCode d k => t.2.1 p) h
    have hlow := congrArg (fun t : LineFourCode d k => t.2.2) h
    have ha : a.val.action = b.val.action := by
      funext i j s
      exact (a.property.1 i j s).trans (b.property.1 i j s).symm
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
  exact (gWith_centralThirdLayerChart_le (LineFourRelators hk)).trans
    ((Nat.card_le_card_of_injective e he).trans (card_lineFourCode_le hd hk))

/-- Line-image charts meet the same uniform budget as aligned charts. -/
theorem gWith_lineFourChart_le {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    gWith (HasLineFourChart d hk) (2 ^ ((2 + k) + d)) ≤
      2 ^ ((k + 2) * (d * (d + 1) / 2) + 2 * k - (d - 2) ^ 2) := by
  refine (gWith_lineFourChart_le_strong hd hk).trans (Nat.pow_le_pow_right (by decide) ?_)
  apply Nat.sub_le_sub_left
  rw [pow_two, pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_lineFourChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_lineFourChart_le

/-- info: 'Erdos1160.Higman.gWith_lineFourChart_le_strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_lineFourChart_le_strong
