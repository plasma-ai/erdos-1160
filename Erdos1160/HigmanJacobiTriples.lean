module

public import Erdos1160.HigmanJacobiRank
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private def jacobiTripleEquivEmbedding (d : ℕ) : JacobiTriple d ≃ (Fin 3 ↪o Fin d) where
  toFun t := OrderEmbedding.ofStrictMono
    (Fin.cons t.val.1 (Fin.cons t.val.2.1 fun _ : Fin 1 => t.val.2.2)) (by
      have h₁ := t.property.1
      have h₂ := t.property.2
      have h₃ := h₁.trans h₂
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | contradiction | exact h₁ | exact h₂ | exact h₃)
  invFun e := ⟨(e 0, e 1, e 2), e.strictMono (by decide), e.strictMono (by decide)⟩
  left_inv t := rfl
  right_inv e := by
    apply RelEmbedding.ext
    intro i
    fin_cases i <;> rfl

private def finTripleEquivPowerset (d : ℕ) :
    (Fin 3 ↪o Fin d) ≃ (Finset.univ : Finset (Fin d)).powersetCard 3 where
  toFun e := ⟨Finset.univ.map e.toEmbedding, by simp [Finset.mem_powersetCard]⟩
  invFun s := s.val.orderEmbOfFin (Finset.mem_powersetCard.mp s.property).2
  left_inv e := (Finset.orderEmbOfFin_unique' _ fun i => Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩).symm
  right_inv s := Subtype.ext (Finset.map_orderEmbOfFin_univ _ _)

theorem card_jacobiTriple (d : ℕ) : Fintype.card (JacobiTriple d) = d.choose 3 := by
  rw [Fintype.card_congr ((jacobiTripleEquivEmbedding d).trans (finTripleEquivPowerset d)),
    Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private def shiftedJacobiTripleEquiv {d r : ℕ} (hr : r ≤ d) :
    {t : JacobiTriple d // ¬ t.val.1.val < r} ≃ JacobiTriple (d - r) := by
  let up (i : Fin (d - r)) : Fin d := ⟨r + i.val, by have := i.isLt; omega⟩
  let down (i : Fin d) (hi : r ≤ i.val) : Fin (d - r) := ⟨i.val - r, by have := i.isLt; omega⟩
  have hd₁ (t : {t : JacobiTriple d // ¬ t.val.1.val < r}) : r ≤ t.val.val.1.val := by omega
  have hd₂ (t : {t : JacobiTriple d // ¬ t.val.1.val < r}) : r ≤ t.val.val.2.1.val :=
    (hd₁ t).trans t.val.property.1.le
  have hd₃ (t : {t : JacobiTriple d // ¬ t.val.1.val < r}) : r ≤ t.val.val.2.2.val :=
    (hd₂ t).trans t.val.property.2.le
  have hdown {i j : Fin d} (hi : r ≤ i.val) (hj : r ≤ j.val) (hij : i < j) : down i hi < down j hj := by
    change i.val - r < j.val - r
    have h : i.val < j.val := hij
    omega
  have hup {i j : Fin (d - r)} (hij : i < j) : up i < up j := Nat.add_lt_add_left hij r
  refine
    { toFun := fun t => ⟨(down t.val.val.1 (hd₁ t), down t.val.val.2.1 (hd₂ t),
        down t.val.val.2.2 (hd₃ t)), hdown (hd₁ t) (hd₂ t) t.val.property.1, hdown (hd₂ t) (hd₃ t) t.val.property.2⟩
      invFun := fun t => ⟨⟨(up t.val.1, up t.val.2.1, up t.val.2.2),
        hup t.property.1, hup t.property.2⟩, by change ¬ r + t.val.1.val < r; omega⟩
      left_inv := fun t => ?_
      right_inv := fun t => ?_ }
  · refine Subtype.ext (Subtype.ext (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))))
    · change r + (t.val.val.1.val - r) = t.val.val.1.val
      omega
    · change r + (t.val.val.2.1.val - r) = t.val.val.2.1.val
      have := hd₂ t
      omega
    · change r + (t.val.val.2.2.val - r) = t.val.val.2.2.val
      have := hd₃ t
      omega
  · refine Subtype.ext (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_)))
    · change r + t.val.1.val - r = t.val.1.val
      omega
    · change r + t.val.2.1.val - r = t.val.2.1.val
      omega
    · change r + t.val.2.2.val - r = t.val.2.2.val
      omega

/-- The Jacobi equations supported on a rank-`r` pairing are exactly the triples
that are not contained in the last `d-r` coordinates. -/
theorem card_supportedJacobiTriple {d r : ℕ} (hr : r ≤ d) :
    Fintype.card (SupportedJacobiTriple d r) = d.choose 3 - (d - r).choose 3 := by
  let e : SupportedJacobiTriple d r ⊕ {t : JacobiTriple d // ¬ t.val.1.val < r} ≃ JacobiTriple d :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun t => if h : t.val.1.val < r then .inl ⟨t, h⟩ else .inr ⟨t, h⟩
      left_inv := by
        rintro (t | t)
        · exact dite_eq_left t.property
        · exact dite_eq_right t.property
      right_inv := fun t => by
        dsimp only
        split <;> rfl }
  have h := Fintype.card_congr e
  rw [Fintype.card_sum, Fintype.card_congr (shiftedJacobiTripleEquiv hr), card_jacobiTriple, card_jacobiTriple] at h
  omega

/-- The exact number of binary coordinates eliminated from a diagonal coefficient family. -/
theorem finrank_ker_diagonalJacobi_add_choose {d k r : ℕ} (hd : r ≤ d) (hk : r ≤ k) :
    Module.finrank (ZMod 2) (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker +
      (d.choose 3 - (d - r).choose 3) = k * (d * (d + 1) / 2) := by
  rw [← card_supportedJacobiTriple hd, finrank_ker_diagonalJacobi_add hk]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.finrank_ker_diagonalJacobi_add_choose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.finrank_ker_diagonalJacobi_add_choose
