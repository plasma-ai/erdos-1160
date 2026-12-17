module

public import Erdos1160.OrderTwentyOneTable
public import Mathlib.Algebra.Group.End

/-!
# Cayley adjacency and rooted automorphisms at order twenty-one
-/

@[expose] public section

namespace Erdos1160

/-- Adjacency in the Cayley digraph determined by a connection list. -/
def cayley21Adj (c : ℕ) (D : List (Fin 21)) (x y : Fin 21) : Bool :=
  D.any fun d => orderTwentyOneMul c x d == y

/-- A rooted automorphism fixes zero and preserves directed adjacency. -/
def Cayley21RootedAut (adj : Fin 21 → Fin 21 → Bool) :=
  {f : Equiv.Perm (Fin 21) // f 0 = 0 ∧ ∀ i j, adj (f i) (f j) = adj i j}

end Erdos1160
