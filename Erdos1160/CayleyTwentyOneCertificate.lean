module

public import Erdos1160.CayleyTwentyOneColors
public import Erdos1160.CayleyTwentyOneGraph
public import Erdos1160.CayleyTwentyOneShapeCover

/-!
# Rooted color certificates for the canonical order-twenty-one graphs
-/

@[expose] public section

namespace Erdos1160

open Finset

/-- The subgroup of order seven and the available subgroups of order three. -/
def cayley21Blocks (c : ℕ) : List (List (Fin 21)) :=
  let seven := (List.finRange 7).map fun x => Fin.ofNat 21 x.val
  let three := if c = 1 then [[0, 7, 14]]
    else (List.finRange 7).map fun a =>
      [0, Fin.ofNat 21 (7 + a.val), Fin.ofNat 21 (14 + (3 * a.val) % 7)]
  seven :: three

/-- Number of refinement rounds needed in each of the four certificates. -/
def cayley21Rounds (c k : ℕ) : ℕ :=
  if c = 1 then 4 else if k = 2 then 3 else 2

/-- A connection list either has a refinement invariant block or is exceptional. -/
def cayley21HasColorBlock (c : ℕ) (D : List (Fin 21)) : Bool :=
  (cayley21Blocks c).any (cayley21IsColorBlock
    (cayley21Colors (cayley21Adj c D) (cayley21Rounds c D.length)))

/-- The exceptional connection list in canonical coordinates. -/
def cayley21IsHeawood (c : ℕ) (D : List (Fin 21)) : Bool :=
  (c == 2) && (D == [7, 12, 14, 15])

/-- The exceptional cyclic connection list in canonical coordinates. -/
def cayley21IsCycle (c : ℕ) (D : List (Fin 21)) : Bool :=
  (c == 1) && (D == [13, 15])

private def cayley21ArrayAt {T : Type} [Inhabited T] (A : Array T) (v : Fin 21) : T :=
  (A[v.val]?).getD default

private def cayley21NeighborRows (adj : Fin 21 → Fin 21 → Bool) :
    Array (List (Fin 21) × List (Fin 21)) :=
  Array.ofFn fun v : Fin 21 => ((List.finRange 21).filter (adj v),
    (List.finRange 21).filter fun w => adj w v)

private theorem cayley21ArrayAt_neighborRows (adj : Fin 21 → Fin 21 → Bool) (v : Fin 21) :
    cayley21ArrayAt (cayley21NeighborRows adj) v =
      ((List.finRange 21).filter (adj v), (List.finRange 21).filter fun w => adj w v) := by
  simp only [cayley21ArrayAt, cayley21NeighborRows, Array.getElem?_ofFn, v.isLt,
    dite_true, Option.getD_some]

private theorem cayley21Sum_neighbors (b : Fin 21 → Bool) (f : Fin 21 → ℕ) :
    (((List.finRange 21).filter b).map f).sum = ∑ x, if b x then f x else 0 := by
  have hn := (List.nodup_finRange 21).filter b
  rw [← List.sum_toFinset f hn, ← Finset.sum_filter]
  have hset : ((List.finRange 21).filter b).toFinset = Finset.univ.filter (fun x => b x) := by
    ext x
    simp
  rw [hset]

private def cayley21SparseSignature (rows : Array (List (Fin 21) × List (Fin 21)))
    (color weight : Fin 21 → ℕ) (x : Fin 21) : ℕ × ℕ × ℕ :=
  let r := cayley21ArrayAt rows x
  (color x, (r.1.map weight).sum, (r.2.map weight).sum)

private def cayley21ColorArrayStep (rows : Array (List (Fin 21) × List (Fin 21)))
    (A : Array ℕ) : Array ℕ :=
  let W := A.map fun i => 5 ^ i
  let sigs := Array.ofFn (cayley21SparseSignature rows (cayley21ArrayAt A) (cayley21ArrayAt W))
  let entries := sigs.toList
  sigs.map fun key => entries.idxOf key

private def cayley21ColorArrayFromRows (rows : Array (List (Fin 21) × List (Fin 21)))
    (seed : Fin 21 → ℕ) : ℕ → Array ℕ
  | 0 => Array.ofFn seed
  | n + 1 => cayley21ColorArrayStep rows (cayley21ColorArrayFromRows rows seed n)

private def cayley21ColorArrayFrom (adj : Fin 21 → Fin 21 → Bool) (seed : Fin 21 → ℕ)
    (n : ℕ) : Array ℕ :=
  cayley21ColorArrayFromRows (cayley21NeighborRows adj) seed n

private theorem cayley21ColorArrayFrom_getElem? (adj : Fin 21 → Fin 21 → Bool)
    (seed : Fin 21 → ℕ) (n : ℕ) (v : Fin 21) :
    (cayley21ColorArrayFrom adj seed n)[v.val]? = some (cayley21ColorsFrom adj seed n v) := by
  induction n generalizing v with
  | zero => simp [cayley21ColorArrayFrom, cayley21ColorArrayFromRows, cayley21ColorsFrom, v.isLt]
  | succ n ih =>
    let A := cayley21ColorArrayFrom adj seed n
    have hprev : cayley21ArrayAt A = cayley21ColorsFrom adj seed n := by
      funext w
      simp only [cayley21ArrayAt, A, ih w, Option.getD_some]
    have hweight : cayley21ArrayAt (A.map fun i => 5 ^ i) =
        (fun w => 5 ^ cayley21ColorsFrom adj seed n w) := by
      funext w
      simp only [cayley21ArrayAt, Array.getElem?_map, A, ih w, Option.map_some, Option.getD_some]
    have hsig : cayley21SparseSignature (cayley21NeighborRows adj) (cayley21ArrayAt A)
        (cayley21ArrayAt (A.map fun i => 5 ^ i)) = cayley21Signature adj (cayley21ColorsFrom adj seed n) := by
      funext w
      simp only [cayley21SparseSignature, cayley21ArrayAt_neighborRows, hprev, hweight,
        cayley21Sum_neighbors, cayley21Signature]
    change (cayley21ColorArrayStep (cayley21NeighborRows adj) A)[v.val]? = _
    simp only [cayley21ColorArrayStep, hsig, Array.getElem?_map, Array.getElem?_ofFn,
      v.isLt, dite_true, Option.map_some, cayley21ColorsFrom, cayley21Refine]

private theorem cayley21ColorArrayFrom_eq (adj : Fin 21 → Fin 21 → Bool)
    (seed : Fin 21 → ℕ) (n : ℕ) :
    cayley21ArrayAt (cayley21ColorArrayFrom adj seed n) = cayley21ColorsFrom adj seed n := by
  funext v
  simp only [cayley21ArrayAt, cayley21ColorArrayFrom_getElem?, Option.getD_some]

private def cayley21FastHasColorBlock (c : ℕ) (D : List (Fin 21)) : Bool :=
  let adj := cayley21Adj c D
  let A := cayley21ColorArrayFrom adj (fun v => if v = 0 then 0 else 1) (cayley21Rounds c D.length)
  (cayley21Blocks c).any (cayley21IsColorBlock (cayley21ArrayAt A))

private theorem cayley21FastHasColorBlock_eq (c : ℕ) (D : List (Fin 21)) :
    cayley21FastHasColorBlock c D = cayley21HasColorBlock c D := by
  simp only [cayley21FastHasColorBlock, cayley21HasColorBlock,
    cayley21ColorArrayFrom_eq, cayley21Colors]

private def cayley21ShapeCheck (c : ℕ) (D : List (Fin 21)) : Bool :=
  cayley21IsCycle c D || (cayley21IsHeawood c D || cayley21FastHasColorBlock c D)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem cayley21ShapeChecks {c k : ℕ} (hc : c = 1 ∨ c = 2) (hk : k = 2 ∨ k = 4) :
    (cayley21CanonicalShapes c k).all (cayley21ShapeCheck c) = true := by
  rcases hc with rfl | rfl <;> rcases hk with rfl | rfl <;> decide +kernel

/-- At valency two or four, the rooted coloring detects a block except for
the two graphs with direct bounds on their rooted stabilizers. -/
theorem cayley21_classify {c k : ℕ} {D : List (Fin 21)}
    (hc : c = 1 ∨ c = 2) (hk : k = 2 ∨ k = 4)
    (hD : D.Sublist (List.finRange 21).tail) (hlen : D.length = k)
    (hcan : cayley21Canonical c D = true)
    (hshape : ((k == 2) || cayley21ConnectionSymmetric c D) = true) :
    cayley21IsCycle c D = true ∨ cayley21IsHeawood c D = true ∨
      cayley21HasColorBlock c D = true := by
  have h := List.all_eq_true.mp (cayley21ShapeChecks hc hk) D
    (cayley21_mem_canonical_shapes hc hk hD hlen hcan hshape)
  simpa only [cayley21ShapeCheck, Bool.or_eq_true, cayley21FastHasColorBlock_eq] using h

end Erdos1160

/-- info: 'Erdos1160.cayley21_classify' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.cayley21_classify
