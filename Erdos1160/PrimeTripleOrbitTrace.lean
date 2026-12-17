module

public import Mathlib.Combinatorics.SimpleGraph.StronglyRegular
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-! # A trace obstruction for strongly regular graphs on 112 vertices -/

@[expose] public section

namespace Erdos1160

private def walkCoeffs {R : Type*} [CommRing R] (k l m : R) : ℕ → R × R × R
  | 0 => (1, 0, 0)
  | t + 1 =>
    let (a, b, c) := walkCoeffs k l m t
    (b * (k - m), a + b * (l - m), b * m + c * k)

private theorem srg_trace_constraint {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n k l m : ℕ}
    (h : G.IsSRGWith n k l m) (q : ℕ) [Fact q.Prime] :
    let w := walkCoeffs (k : ZMod q) (l : ZMod q) (m : ZMod q) q
    (n : ZMod q) * (w.1 + w.2.2) = 0 := by
  let A := G.adjMatrix (ZMod q)
  let J : Matrix V V (ZMod q) := Matrix.of 1
  have hJA : J * A = (k : ZMod q) • J := by
    ext v w
    simp [J, A, SimpleGraph.card_neighborFinset_eq_degree, h.regular w]
  have hC : Gᶜ.adjMatrix (ZMod q) = J - 1 - A := by
    have hs := G.one_add_adjMatrix_add_compl_adjMatrix_eq_of_one (ZMod q)
    rw [G.compl_adjMatrix_eq_adjMatrix_compl (ZMod q)] at hs
    change 1 + A + Gᶜ.adjMatrix (ZMod q) = J at hs
    rw [← hs]
    abel
  have hAA : A * A = (k : ZMod q) • (1 : Matrix V V (ZMod q)) +
      (l : ZMod q) • A + (m : ZMod q) • (J - 1 - A) := by
    rw [← hC, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
    exact (pow_two A).symm.trans h.matrix_eq
  have hpow (t : ℕ) :
      let w := walkCoeffs (k : ZMod q) (l : ZMod q) (m : ZMod q) t
      A ^ t = w.1 • (1 : Matrix V V (ZMod q)) + w.2.1 • A + w.2.2 • J := by
    induction t with
    | zero => simp [walkCoeffs]
    | succ t ih =>
      obtain ⟨a, b, c, hw⟩ : ∃ a b c, walkCoeffs (k : ZMod q) (l : ZMod q) (m : ZMod q) t =
          (a, b, c) := ⟨_, _, _, rfl⟩
      simp only [walkCoeffs, hw]
      simp only [hw] at ih
      rw [pow_succ, ih, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
        one_mul, hAA, hJA]
      module
  have htr := ZMod.trace_pow_card A
  have hJ : J.trace = (n : ZMod q) := by simp [J, Matrix.trace, h.card]
  have hA : A.trace = 0 := G.trace_adjMatrix (ZMod q)
  rw [hpow q, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_one, h.card, hJ, hA, zero_pow (Fact.out : q.Prime).ne_zero] at htr
  dsimp only at htr ⊢
  rw [mul_add]
  simpa [mul_comm] using htr

private theorem no_srg_112_37_table :
    ∀ l : Fin 38, ∀ m : Fin 19, 37 * (37 - l.val - 1) = 74 * m.val →
      ¬ ((let w := walkCoeffs (37 : ZMod 3) l.val m.val 3; 112 * (w.1 + w.2.2) = 0) ∧
         (let w := walkCoeffs (37 : ZMod 5) l.val m.val 5; 112 * (w.1 + w.2.2) = 0) ∧
         (let w := walkCoeffs (37 : ZMod 13) l.val m.val 13; 112 * (w.1 + w.2.2) = 0) ∧
         (let w := walkCoeffs (37 : ZMod 19) l.val m.val 19; 112 * (w.1 + w.2.2) = 0)) := by
  decide +kernel

set_option maxHeartbeats 3000000 in
theorem not_isSRGWith_112_37 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (l m : ℕ) : ¬ G.IsSRGWith 112 37 l m := by
  intro h
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (h.card ▸ (by decide : 0 < 112))
  obtain ⟨w, hw⟩ := (G.degree_pos_iff_exists_adj v).mp (h.regular v ▸ (by decide : 0 < 37))
  have hl := G.card_commonNeighbors_le_degree_left v w
  rw [h.of_adj v w hw, h.regular v] at hl
  have hp := h.param_eq G (by decide)
  change 37 * (37 - l - 1) = 74 * m at hp
  apply no_srg_112_37_table ⟨l, by omega⟩ ⟨m, by omega⟩ hp
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let : Fact (Nat.Prime 19) := ⟨by decide⟩
  exact ⟨srg_trace_constraint G h 3, srg_trace_constraint G h 5,
    srg_trace_constraint G h 13, srg_trace_constraint G h 19⟩

end Erdos1160

/-- info: 'Erdos1160.not_isSRGWith_112_37' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.not_isSRGWith_112_37
