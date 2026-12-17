module

public import Erdos1160.HigmanCyclicThirdLayerChart
public import Erdos1160.HigmanRankOneResidualCount

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Count relators when the binary coefficients and action obey independent
conditions. The two families of cyclic coordinates remain free. -/
theorem card_cyclicThirdLayerRestrictedRelators {d k : ℕ}
    (B : (Idx d → Fin k → ZMod 2) → Prop) (A : (Fin d → Fin k → ZMod 2) → Prop) :
    Nat.card {c : CyclicThirdLayerRelatorData d k // A c.action ∧ B (fun p => (c.coeff p).1)} =
      Nat.card {b // B b} * (2 ^ (2 * (d * (d + 1) / 2) + 2 * k) * Nat.card {a // A a}) := by
  let X := {c : CyclicThirdLayerRelatorData d k // A c.action ∧ B (fun p => (c.coeff p).1)}
  let Y := {b // B b} × (Idx d → ZMod 4) × (Fin k → ZMod 4) × {a // A a}
  let e : X ≃ Y :=
    { toFun := fun c => (⟨fun p => (c.val.coeff p).1, c.property.2⟩,
        (fun p => (c.val.coeff p).2), c.val.lowerSquare, ⟨c.val.action, c.property.1⟩)
      invFun := fun c => ⟨⟨fun p => (c.1.val p, c.2.1 p), c.2.2.1, c.2.2.2.val⟩,
        c.2.2.2.property, c.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  simp only [Y, Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_zmod,
    Nat.card_eq_fintype_card (α := Idx d), card_idx]
  rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul, pow_add]
  ac_rfl

private def strictCyclicCoefficients {d k : ℕ} (hk : 2 ≤ k) (b : Idx d → Fin k → ZMod 2) : Prop :=
  (∀ p : RankOneHPair d, b p.val ⟨0, by omega⟩ = 0) ∧
    (∀ p : Idx d, p.val.1 < p.val.2 → b p ⟨1, by omega⟩ = 0)

/-- A fixed rank-one scalar action and the two sets of omitted binary coefficients. -/
def CyclicRankOneStrictRelators {d k : ℕ} (hk : 2 ≤ k) (c : CyclicThirdLayerRelatorData d k) : Prop :=
  (∀ i j, c.action i j = if i.val = 0 ∧ j.val = 0 then 1 else 0) ∧
    (∀ p : RankOneHPair d, (c.coeff p.val).1 ⟨0, by omega⟩ = 0) ∧
    (∀ p : Idx d, p.val.1 < p.val.2 → (c.coeff p).1 ⟨1, by omega⟩ = 0)

/-- Groups admitting this cyclic third-layer chart. -/
def HasCyclicRankOneStrictChart {k : ℕ} (d : ℕ) (hk : 2 ≤ k) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : CyclicThirdLayerRelatorData d k,
    CyclicRankOneStrictRelators hk c ∧ Nonempty (CyclicThirdLayerChart c G)

private abbrev CyclicStrictStrictPair (d : ℕ) := {p : Idx d // p.val.1 < p.val.2}

private abbrev CyclicStrictOmitted {d k : ℕ} (u : Idx d × Fin k) : Prop :=
  ((u.1.val.1 < u.1.val.2 ∧ 0 < u.1.val.1.val) ∧ u.2.val = 0) ∨
    (u.1.val.1 < u.1.val.2 ∧ u.2.val = 1)

private theorem card_cyclicStrictStrictPair (d : ℕ) :
    Fintype.card (CyclicStrictStrictPair d) = d.choose 2 := by
  let up (p : CyclicStrictStrictPair d) : Fin (d + 1) × Fin (d + 1) :=
    (p.val.val.1.succ, p.val.val.2.succ)
  have hup (p : CyclicStrictStrictPair d) : (up p).1 < (up p).2 := Fin.succ_lt_succ_iff.mpr p.property
  let down (i : Fin (d + 1)) (hi : 0 < i.val) : Fin d := ⟨i.val - 1, by have := i.isLt; omega⟩
  let pairDown (p : RankOneHPair (d + 1)) :=
    (down p.val.val.1 p.property.2, down p.val.val.2 (lt_trans p.property.2 p.property.1))
  have hdown (p : RankOneHPair (d + 1)) : (pairDown p).1 < (pairDown p).2 := by
    change p.val.val.1.val - 1 < p.val.val.2.val - 1
    have h : p.val.val.1.val < p.val.val.2.val := p.property.1
    have := p.property.2
    omega
  let e : CyclicStrictStrictPair d ≃ RankOneHPair (d + 1) :=
    { toFun := fun p => ⟨⟨up p, (hup p).le⟩, hup p, Nat.succ_pos _⟩
      invFun := fun p => ⟨⟨pairDown p, (hdown p).le⟩, hdown p⟩
      left_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext
        (Fin.ext (Nat.add_sub_cancel _ _)) (Fin.ext (Nat.add_sub_cancel _ _))))
      right_inv := fun p => Subtype.ext (Subtype.ext (Prod.ext
        (Fin.ext (Nat.sub_add_cancel p.property.2))
        (Fin.ext (Nat.sub_add_cancel (lt_trans p.property.2 p.property.1))))) }
  rw [Fintype.card_congr e, card_rankOneHPair, Nat.add_sub_cancel]

private theorem card_cyclicStrictOmitted {d k : ℕ} (hk : 2 ≤ k) :
    Fintype.card {u : Idx d × Fin k // CyclicStrictOmitted u} = (d - 1).choose 2 + d.choose 2 := by
  let e : {u : Idx d × Fin k // CyclicStrictOmitted u} ≃ RankOneHPair d ⊕ CyclicStrictStrictPair d :=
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
  rw [Fintype.card_congr e, Fintype.card_sum, card_rankOneHPair, card_cyclicStrictStrictPair]

private theorem cyclicStrictSaving_eq (d : ℕ) (hd : 2 ≤ d) :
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

private theorem card_strictCyclicCoefficients_le {d k : ℕ} (hk : 2 ≤ k) :
    Nat.card {b // strictCyclicCoefficients (d := d) hk b} ≤
      2 ^ (k * (d * (d + 1) / 2) - ((d - 1).choose 2 + d.choose 2)) := by
  let X := {b // strictCyclicCoefficients (d := d) hk b}
  let Y := {u : Idx d × Fin k // ¬ CyclicStrictOmitted u}
  let e (b : X) : Y → ZMod 2 := fun u => b.val u.val.1 u.val.2
  have he : Function.Injective e := by
    intro a b h
    apply Subtype.ext
    funext p j
    by_cases hp : CyclicStrictOmitted (p, j)
    · rcases hp with hp | hp
      · have hj : j = (⟨0, by omega⟩ : Fin k) := Fin.ext hp.2
        rw [hj]
        exact (a.property.1 ⟨p, hp.1⟩).trans (b.property.1 ⟨p, hp.1⟩).symm
      · have hj : j = (⟨1, by omega⟩ : Fin k) := Fin.ext hp.2
        rw [hj]
        exact (a.property.2 p hp.1).trans (b.property.2 p hp.1).symm
    · exact congrFun h ⟨(p, j), hp⟩
  refine (Nat.card_le_card_of_injective e he).trans ?_
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]
  rw [show Fintype.card Y = Fintype.card (Idx d × Fin k) -
      Fintype.card {u : Idx d × Fin k // CyclicStrictOmitted u} from
    Fintype.card_subtype_compl CyclicStrictOmitted, card_cyclicStrictOmitted hk,
    Fintype.card_prod, Fintype.card_fin, card_idx, Nat.mul_comm k]

/-- Fixed rank-one action charts save the square of the hyperplane dimension. -/
theorem gWith_cyclicRankOneStrictChart_le_strong {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    gWith (HasCyclicRankOneStrictChart d hk) (2 ^ ((2 + k) + d)) ≤
      2 ^ ((k + 2) * (d * (d + 1) / 2) + 2 * k - (d - 1) ^ 2) := by
  let D := d * (d + 1) / 2
  let S := (d - 1).choose 2 + d.choose 2
  let a₀ (i : Fin d) (j : Fin k) : ZMod 2 := if i.val = 0 ∧ j.val = 0 then 1 else 0
  let T := {a : Fin d → Fin k → ZMod 2 // ∀ i j, a i j = a₀ i j}
  let : Nonempty T := ⟨⟨a₀, fun _ _ => rfl⟩⟩
  let : Subsingleton T := ⟨fun a b => Subtype.ext
    (funext fun i => funext fun j => (a.property i j).trans (b.property i j).symm)⟩
  have hS : S ≤ k * D := by
    let O := {u : Idx d × Fin k // CyclicStrictOmitted u}
    have h := Fintype.card_le_of_injective (fun u : O => u.val) Subtype.val_injective
    simpa only [O, card_cyclicStrictOmitted hk, Fintype.card_prod, Fintype.card_fin, card_idx,
      D, S, Nat.mul_comm D k] using h
  refine (gWith_cyclicThirdLayerChart_le (CyclicRankOneStrictRelators hk)).trans ?_
  change Nat.card {c : CyclicThirdLayerRelatorData d k //
    (∀ i j, c.action i j = a₀ i j) ∧ strictCyclicCoefficients hk (fun p => (c.coeff p).1)} ≤ _
  rw [card_cyclicThirdLayerRestrictedRelators (strictCyclicCoefficients hk)
    (fun a => ∀ i j, a i j = a₀ i j)]
  change Nat.card {b // strictCyclicCoefficients (d := d) hk b} *
    (2 ^ (2 * D + 2 * k) * Nat.card T) ≤ _
  rw [show Nat.card T = 1 from Nat.card_unique, mul_one]
  calc
    _ ≤ 2 ^ (k * D - S) * 2 ^ (2 * D + 2 * k) :=
      Nat.mul_le_mul_right _ (card_strictCyclicCoefficients_le hk)
    _ = 2 ^ ((k + 2) * D + 2 * k - S) := by
      rw [← pow_add]
      congr 1
      rw [Nat.add_mul]
      omega
    _ ≤ _ := by
      dsimp only [S]
      rw [cyclicStrictSaving_eq d hd]

/-- The cyclic rank-one charts satisfy the uniform third-layer budget. -/
theorem gWith_cyclicRankOneStrictChart_le {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    gWith (HasCyclicRankOneStrictChart d hk) (2 ^ ((2 + k) + d)) ≤
      2 ^ ((k + 2) * (d * (d + 1) / 2) + 2 * k - (d - 2) ^ 2) := by
  refine (gWith_cyclicRankOneStrictChart_le_strong hd hk).trans (Nat.pow_le_pow_right (by decide) ?_)
  apply Nat.sub_le_sub_left
  rw [pow_two, pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_cyclicThirdLayerRestrictedRelators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_cyclicThirdLayerRestrictedRelators

/-- info: 'Erdos1160.Higman.gWith_cyclicRankOneStrictChart_le_strong' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_cyclicRankOneStrictChart_le_strong

/-- info: 'Erdos1160.Higman.gWith_cyclicRankOneStrictChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_cyclicRankOneStrictChart_le
