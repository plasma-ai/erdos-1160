module

public import Erdos1160.CentralChildParentBound
public import Erdos1160.CentralChildPackedBilinear
import all Erdos1160.BinaryPivotCertificate
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Checked bar cycles constrain the parent action and square
-/

@[expose] public section

open Finset BigOperators

namespace Erdos1160.CentralChild

open BinaryPivot

/-- The four free-coordinate masks and action mask of one normalized parent triple. -/
structure BarTerm where
  x : Fin 64
  y : Fin 64
  z : Fin 64
  xy : Fin 64
  yz : Fin 64
  actionX : ℕ
  factorXY : ℕ
  factorYZ : ℕ
  factorXY_Z : ℕ
  factorX_YZ : ℕ
  deriving Inhabited

def edge (a b : Fin 64) := if a = 0 ∨ b = 0 then 0 else unit (finProdFinEquiv (a,b))

def BarTerm.boundary (t : BarTerm) : ℕ :=
  (edge t.x t.y ^^^ edge t.xy t.z) ^^^ (edge t.y t.z ^^^ edge t.x t.yz)

def BarTerm.cup (t : BarTerm) : ℕ × ℕ := (t.actionX, t.factorYZ)
def BarTerm.square (t : BarTerm) : List (ℕ × ℕ) := [(t.factorXY,t.factorXY_Z),(t.factorYZ,t.factorX_YZ)]

def BarCycleChecked (n : ℕ) (ts : List BarTerm) (rows : Fin 5 → ℕ) : Prop :=
  xorWords (ts.map BarTerm.boundary) = 0 ∧
  (∀ i : Fin 4, productRow (ts.map BarTerm.cup) i.val = rows i.castSucc) ∧
  (∀ i j : Fin n, (productRow (ts.flatMap BarTerm.square) i.val).testBit j.val =
    (productRow (ts.flatMap BarTerm.square) j.val).testBit i.val) ∧
  ∀ i : Fin n, (productRow (ts.flatMap BarTerm.square) i.val).testBit i.val = (rows 4).testBit i.val

private theorem eval_edge (u : Fin 64 → Fin 64 → ZMod 2) (hu₁ : ∀ a, u 0 a = 0)
    (hu₂ : ∀ a, u a 0 = 0) (a b : Fin 64) :
    rowValue (fun j : Fin (64*64) => u (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2) (edge a b) =
      u a b := by
  by_cases h : a = 0 ∨ b = 0
  · rw [edge, ite_eq_left h, rowValue_zero]
    rcases h with rfl | rfl
    · exact (hu₁ _).symm
    · exact (hu₂ _).symm
  · rw [edge, ite_eq_right h, rowValue_unit, finProdFinEquiv.symm_apply_apply]

private theorem bar_balance : ∀ u v a b k d : ZMod 2, u+a*d = v+k+b*d → u+v = k+(a+b)*d := by decide +kernel

/-- Matching a stored triple to the actual group multiplication, action, and parent cocycle. -/
def BarTerm.Realizes {Q : Type} [Group Q] (t : BarTerm) (e : Fin 64 → Q) (f : Q → Q → ZMod 2)
    (act : Q → ZMod 2) {n : ℕ} (v : Fin n → ZMod 2) (a : Fin 4 → ZMod 2) : Prop :=
  e t.xy = e t.x * e t.y ∧ e t.yz = e t.y * e t.z ∧ act (e t.x) = rowValue a t.actionX ∧
    f (e t.x) (e t.y) = rowValue v t.factorXY ∧ f (e t.y) (e t.z) = rowValue v t.factorYZ ∧
    f (e t.xy) (e t.z) = rowValue v t.factorXY_Z ∧ f (e t.x) (e t.yz) = rowValue v t.factorX_YZ

set_option maxRecDepth 4096 in
/-- Every valid cycle yields one packed linear equation on the five marked bits. -/
theorem bar_cycle_row {Q : Type} [Group Q] {I : Type} (w : CentralTwoGeneratorWords Q I)
    {c : Q → Q → ZMod 2} {d : ParentData Q} (hd : Admissible (c := c) w d)
    (e : Fin 64 → Q) (he : e 0 = 1) {n : ℕ} (v : Fin n → ZMod 2) (a : Fin 4 → ZMod 2)
    (ts : List BarTerm) (rows : Fin 5 → ℕ) (hc : BarCycleChecked n ts rows)
    (ht : ∀ t ∈ ts, t.Realizes e c d.action v a) :
    (∑ i : Fin 4, a i * rowValue v (rows i.castSucc)) + rowValue v (rows 4) * d.kernelSquare = 0 := by
  let u (i j : Fin 64) := d.factor (e i) (e j)
  let read (j : Fin (64*64)) := u (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  have hread (b k : Fin 64) : rowValue read (edge b k) = u b k :=
    eval_edge u (fun k => by dsimp [u]; rw [he]; exact hd.2.2.1 _) (fun k => by dsimp [u]; rw [he]; exact hd.2.1 _) b k
  let cp (p : ℕ × ℕ) := rowValue a p.1 * rowValue v p.2
  let sq (p : ℕ × ℕ) := rowValue v p.1 * rowValue v p.2
  have hlocal (t : BarTerm) (hmem : t ∈ ts) : rowValue read t.boundary =
      cp t.cup + (t.square.map sq).sum * d.kernelSquare := by
    obtain ⟨hx,hy,ha,h₁,h₂,h₃,h₄⟩ := ht t hmem
    have h := hd.2.2.2.2 (e t.x) (e t.y) (e t.z)
    rw [← hx, ← hy, ha, h₁, h₂, h₃, h₄] at h
    unfold BarTerm.boundary
    simp only [rowValue_xor, hread]
    change (d.factor _ _ + d.factor _ _) + (d.factor _ _ + d.factor _ _) =
      rowValue a t.actionX * rowValue v t.factorYZ +
        ((rowValue v t.factorXY * rowValue v t.factorXY_Z) +
          ((rowValue v t.factorYZ * rowValue v t.factorX_YZ) + 0)) * d.kernelSquare
    rw [add_zero, mul_comm (rowValue a t.actionX)]
    exact bar_balance _ _ _ _ _ _ h
  have hsum : rowValue read (xorWords (ts.map BarTerm.boundary)) =
    ((ts.map BarTerm.cup).map cp).sum + ((ts.flatMap BarTerm.square).map sq).sum * d.kernelSquare := by
    clear hc ht
    rw [rowValue_xorWords]
    induction ts with
    | nil => simp
    | cons t ts ih =>
      have hi := ih (fun s hs => hlocal s (List.mem_cons_of_mem _ hs))
      simp only [List.map_cons, List.flatMap_cons, List.map_append, List.sum_append, List.sum_cons]
      rw [hlocal t List.mem_cons_self, hi]
      ring
  rw [hc.1, rowValue_zero] at hsum
  have hcup := eval_products a v (ts.map BarTerm.cup)
  have hsquare := eval_square_products v (ts.flatMap BarTerm.square) (rows 4) hc.2.2.1 hc.2.2.2
  change ((ts.map BarTerm.cup).map cp).sum = _ at hcup
  change ((ts.flatMap BarTerm.square).map sq).sum = _ at hsquare
  rw [hcup, hsquare] at hsum
  simpa only [hc.2.1] using hsum.symm

end Erdos1160.CentralChild
