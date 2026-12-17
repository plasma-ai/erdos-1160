module

public import Erdos1160.HigmanJacobiProfile
import Mathlib.Data.Fintype.Sum
import Mathlib.Order.Fin.Basic

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- Rank-two diagonal Jacobi data with one fixed coordinate zero on strict pairs. -/
abbrev DiagonalRankTwoStrictCoefficients (d : ℕ) {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :=
  {b : Idx d → Fin k → ZMod 2 //
    jacobiCoefficientMap (diagonalCommutatorPairing hk) b = 0 ∧
    ∀ p : Idx d, p.val.1 < p.val.2 → b p j = 0}

private abbrev StrictPair (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

private theorem card_strictPair (d : ℕ) : Fintype.card (StrictPair d) = d.choose 2 := by
  classical
  let E (p : StrictPair d) : {q : Sym2 (Fin d) // ¬ q.IsDiag} :=
    ⟨Sym2.mk p.val.1 p.val.2, fun h => p.property.ne (Sym2.mk_isDiag_iff.mp h)⟩
  have hinj : Function.Injective E := by
    intro p q h
    have he : (⟨p.val, p.property.le⟩ : Idx d) = ⟨q.val, q.property.le⟩ :=
      Sym2.sortEquiv.symm.injective (congrArg Subtype.val h)
    exact Subtype.ext (congrArg (fun x : Idx d => x.val) he)
  have hsurj : Function.Surjective E := by
    intro p
    let q := Sym2.sortEquiv p.val
    have hq : Sym2.mk q.val.1 q.val.2 = p.val := Sym2.sortEquiv.symm_apply_apply p.val
    have hlt : q.val.1 < q.val.2 := lt_of_le_of_ne q.property fun h =>
      p.property (hq ▸ Sym2.mk_isDiag_iff.mpr h)
    exact ⟨⟨q.val, hlt⟩, Subtype.ext hq⟩
  rw [Fintype.card_congr (Equiv.ofBijective E ⟨hinj, hsurj⟩), Sym2.card_subtype_not_diag,
    Fintype.card_fin]

private def strictAt {d k : ℕ} (j : Fin k) (q : Idx d × Fin k) : Prop :=
  q.1.val.1 < q.1.val.2 ∧ q.2 = j

private def strictAwayAt {d k : ℕ} (a : Fin d) (j : Fin k) (q : Idx d × Fin k) : Prop :=
  q.1.val.1 < q.1.val.2 ∧ q.1.val.1 ≠ a ∧ q.1.val.2 ≠ a ∧ q.2 = j

private theorem card_strictAt {d k : ℕ} (j : Fin k) :
    Nat.card {q : Idx d × Fin k // strictAt j q} = d.choose 2 := by
  classical
  let e : StrictPair d ≃ {q : Idx d × Fin k // strictAt j q} :=
    { toFun := fun p => ⟨(⟨p.val, p.property.le⟩, j), p.property, rfl⟩
      invFun := fun q => ⟨q.val.1.val, q.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun q => Subtype.ext (Prod.ext rfl q.property.2.symm) }
  rw [Nat.card_congr e.symm, Nat.card_eq_fintype_card, card_strictPair]

private theorem card_strictAwayAt {d k : ℕ} (a : Fin d) (j : Fin k) :
    Nat.card {q : Idx d × Fin k // strictAwayAt a j q} = (d - 1).choose 2 := by
  classical
  cases d with
  | zero => exact Fin.elim0 a
  | succ d =>
    let I := {q : Idx (d + 1) × Fin k // strictAwayAt a j q}
    let E (p : StrictPair d) : I :=
      ⟨(⟨(a.succAbove p.val.1, a.succAbove p.val.2), (Fin.strictMono_succAbove a p.property).le⟩, j),
        Fin.strictMono_succAbove a p.property, Fin.succAbove_ne _ _, Fin.succAbove_ne _ _, rfl⟩
    have hinj : Function.Injective E := by
      intro p q h
      have hu := congrArg (fun z : I => z.val.1.val.1) h
      have hv := congrArg (fun z : I => z.val.1.val.2) h
      exact Subtype.ext (Prod.ext (Fin.succAbove_right_injective hu) (Fin.succAbove_right_injective hv))
    have hsurj : Function.Surjective E := by
      intro p
      obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq p.property.2.1
      obtain ⟨v, hv⟩ := Fin.exists_succAbove_eq p.property.2.2.1
      have huv : u < v := (Fin.strictMono_succAbove a).lt_iff_lt.mp (by
        rw [hu, hv]
        exact p.property.1)
      exact ⟨⟨(u, v), huv⟩, Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hu hv)) p.property.2.2.2.symm)⟩
    change Nat.card I = d.choose 2
    rw [Nat.card_congr (Equiv.ofBijective E ⟨hinj, hsurj⟩).symm, Nat.card_eq_fintype_card,
      card_strictPair]

private theorem card_retained {d k : ℕ} (P Q : Idx d × Fin k → Prop) (h : Disjoint P Q) :
    Nat.card {q // ¬ (P q ∨ Q q)} =
    (d * (d + 1) / 2) * k - (Nat.card {q // P q} + Nat.card {q // Q q}) := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun q => P q ∨ Q q),
    Fintype.card_subtype_or_disjoint P Q h, Fintype.card_prod, card_idx, Fintype.card_fin,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]

private theorem active_one_zero_of_away {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k)
    (b : DiagonalRankTwoStrictCoefficients d hk ⟨0, by omega⟩)
    (p : Idx d) (hp : p.val.1 < p.val.2)
    (hi : p.val.1 ≠ ⟨1, by omega⟩) (hj : p.val.2 ≠ ⟨1, by omega⟩) :
    b.val p ⟨1, by omega⟩ = 0 := by
  let o : Fin d := ⟨1, by omega⟩
  have hi' : p.val.1.val ≠ 1 := fun h => hi (Fin.ext h)
  have hj' : p.val.2.val ≠ 1 := fun h => hj (Fin.ext h)
  have hp' : p.val.1.val < p.val.2.val := hp
  have h₂j : ¬ p.val.2.val < 2 := by omega
  by_cases hz : p.val.1.val = 0
  · have hio : p.val.1 < o := by change p.val.1.val < 1; omega
    have hoj : o < p.val.2 := by change 1 < p.val.2.val; omega
    let t : JacobiTriple d := ⟨(p.val.1, o, p.val.2), hio, hoj⟩
    have h := congrFun b.property.1 t
    change diagonalCommutatorPairing hk p.val.1 (b.val ⟨(o, p.val.2), hoj.le⟩) +
      diagonalCommutatorPairing hk o (b.val p) +
      diagonalCommutatorPairing hk p.val.2 (b.val ⟨(p.val.1, o), hio.le⟩) = 0 at h
    have hzero := b.property.2 (⟨(o, p.val.2), hoj.le⟩ : Idx d) hoj
    dsimp only [o] at hzero
    simpa [diagonalCommutatorPairing, hz, h₂j, o, hzero] using h
  · have hoi : o < p.val.1 := by change 1 < p.val.1.val; omega
    have hoj := hoi.trans hp
    have h₂i : ¬ p.val.1.val < 2 := by omega
    let t : JacobiTriple d := ⟨(o, p.val.1, p.val.2), hoi, hp⟩
    have h := congrFun b.property.1 t
    change diagonalCommutatorPairing hk o (b.val p) +
      diagonalCommutatorPairing hk p.val.1 (b.val ⟨(o, p.val.2), hoj.le⟩) +
      diagonalCommutatorPairing hk p.val.2 (b.val ⟨(o, p.val.1), hoi.le⟩) = 0 at h
    simpa [diagonalCommutatorPairing, h₂i, h₂j, o] using h

/-- If the zero strict coordinate is active, the other active coordinate vanishes on every
strict edge avoiding its pivot vertex. -/
theorem card_diagonalRankTwoCoefficients_zeroStrict_active_le {d k : ℕ}
    (hd : 2 ≤ d) (hk : 2 ≤ k) :
    Nat.card (DiagonalRankTwoStrictCoefficients d hk ⟨0, by omega⟩) ≤
      2 ^ ((d * (d + 1) / 2) * k - (d.choose 2 + (d - 1).choose 2)) := by
  classical
  let a : Fin d := ⟨1, by omega⟩
  let j₀ : Fin k := ⟨0, by omega⟩
  let j₁ : Fin k := ⟨1, by omega⟩
  let P := strictAt (d := d) j₀
  let Q := strictAwayAt a j₁
  let e (b : DiagonalRankTwoStrictCoefficients d hk j₀) :
      {q // ¬ (P q ∨ Q q)} → ZMod 2 := fun q => b.val q.val.1 q.val.2
  have hdis : Disjoint P Q := by
    intro R hRP hRQ q hq
    have hp := (hRP q hq).2
    have hq' := (hRQ q hq).2.2.2
    exact (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val (hp.symm.trans hq'))
  have he : Function.Injective e := by
    intro b b' h
    apply Subtype.ext
    funext p j
    by_cases hp : P (p, j)
    · have hj : j = j₀ := hp.2
      subst j
      exact (b.property.2 p hp.1).trans (b'.property.2 p hp.1).symm
    by_cases hq : Q (p, j)
    · have hj : j = j₁ := hq.2.2.2
      subst j
      exact (active_one_zero_of_away hd hk b p hq.1 hq.2.1 hq.2.2.1).trans
        (active_one_zero_of_away hd hk b' p hq.1 hq.2.1 hq.2.2.1).symm
    exact congrFun h ⟨(p, j), not_or.mpr ⟨hp, hq⟩⟩
  have h := Nat.card_le_card_of_injective e he
  rwa [Nat.card_fun, Nat.card_zmod, card_retained P Q hdis, card_strictAt, card_strictAwayAt] at h

private def rankTwoPivot {d k : ℕ} (q : Idx d × Fin k) : Prop :=
  q.2.val < 2 ∧ q.2.val < q.1.val.1.val ∧ q.1.val.1 < q.1.val.2

private theorem card_rankTwoPivot {d k : ℕ} (hd : 2 ≤ d) (hk : 2 ≤ k) :
    Nat.card {q : Idx d × Fin k // rankTwoPivot q} = d.choose 3 - (d - 2).choose 3 := by
  classical
  let e : {q : Idx d × Fin k // rankTwoPivot q} ≃ SupportedJacobiTriple d 2 :=
    { toFun := fun q =>
        ⟨⟨(⟨q.val.2.val, q.property.2.1.trans q.val.1.val.1.isLt⟩,
            q.val.1.val.1, q.val.1.val.2), q.property.2.1, q.property.2.2⟩, q.property.1⟩
      invFun := fun t =>
        ⟨(⟨(t.val.val.2.1, t.val.val.2.2), t.val.property.2.le⟩,
          ⟨t.val.val.1.val, t.property.trans_le hk⟩),
          t.property, t.val.property.1, t.val.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, card_supportedJacobiTriple hd]

/-- A zero strict coordinate outside the active pairing saves every strict pair in that
coordinate in addition to all rank-two Jacobi pivots. -/
theorem card_diagonalRankTwoCoefficients_zeroStrict_independent_le {d k : ℕ}
    (hd : 2 ≤ d) (hk : 2 ≤ k) (j : Fin k) (hj : 2 ≤ j.val) :
    Nat.card (DiagonalRankTwoStrictCoefficients d hk j) ≤
      2 ^ ((d * (d + 1) / 2) * k - (d.choose 2 + (d.choose 3 - (d - 2).choose 3))) := by
  classical
  let P := strictAt (d := d) j
  let Q : Idx d × Fin k → Prop := rankTwoPivot
  let e (b : DiagonalRankTwoStrictCoefficients d hk j) :
      {q // ¬ (P q ∨ Q q)} → ZMod 2 := fun q => b.val q.val.1 q.val.2
  have hdis : Disjoint P Q := by
    intro R hRP hRQ q hq
    have hp := (hRP q hq).2
    exact (not_lt_of_ge (hp.symm ▸ hj)) (hRQ q hq).1
  have he : Function.Injective e := by
    intro b b' h
    have hread (p : Idx d) (l : Fin k) (hq : ¬ Q (p, l)) : b.val p l = b'.val p l := by
      by_cases hp : P (p, l)
      · have hl : l = j := hp.2
        subst l
        exact (b.property.2 p hp.1).trans (b'.property.2 p hp.1).symm
      · exact congrFun h ⟨(p, l), not_or.mpr ⟨hp, hq⟩⟩
    let γ (t : SupportedJacobiTriple d 2) : ZMod 2 :=
      let p : Idx d := ⟨(t.val.val.2.1, t.val.val.2.2), t.val.property.2.le⟩
      let l : Fin k := ⟨t.val.val.1.val, t.property.trans_le hk⟩
      b.val p l - b'.val p l
    have hs : b.val - b'.val = diagonalJacobiSection γ := by
      funext p l
      change b.val p l - b'.val p l = diagonalJacobiSection γ p l
      by_cases hq : l.val < 2 ∧ l.val < p.val.1.val ∧ p.val.1 < p.val.2
      · simp [diagonalJacobiSection, hq, γ]
      · rw [diagonalJacobiSection, dite_eq_right hq]
        exact sub_eq_zero.mpr (hread p l hq)
    have hzero : jacobiCoefficientMap (diagonalCommutatorPairing hk) (b.val - b'.val) = 0 := by
      rw [map_sub, b.property.1, b'.property.1, sub_self]
    have hγ (t : SupportedJacobiTriple d 2) : γ t = 0 := by
      have ht := congrFun hzero t.val
      rw [hs, jacobiCoefficientMap_diagonal_section, dite_eq_left t.property] at ht
      exact ht
    apply Subtype.ext
    apply sub_eq_zero.mp
    rw [hs]
    funext p l
    simp [diagonalJacobiSection, hγ]
  have h := Nat.card_le_card_of_injective e he
  rwa [Nat.card_fun, Nat.card_zmod, card_retained P Q hdis, card_strictAt, card_rankTwoPivot hd hk] at h

end Erdos1160.Higman
