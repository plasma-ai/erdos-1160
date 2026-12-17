module

public import Erdos1160.OrderTwentyOneTable
public import Mathlib.Data.List.FinRange

/-!
# Canonical sparse connection lists at order twenty-one
-/

@[expose] public section

namespace Erdos1160

/-- The canonical connection lists in the cyclic and nonabelian models
at valencies two and four. -/
def cayley21CanonicalShapes (c k : ℕ) : List (List (Fin 21)) :=
  if c = 1 then
    if k = 2 then
      [[13, 15], [10, 15], [10, 11], [9, 15], [8, 15],
        [8, 14], [8, 10], [8, 9], [7, 14], [7, 8],
        [6, 8], [5, 8], [4, 8], [3, 8], [3, 4],
        [2, 8], [1, 8], [1, 7], [1, 3], [1, 2]]
    else
      [[12, 13, 15, 16], [11, 13, 15, 17], [10, 11, 17, 18], [7, 13, 14, 15], [3, 4, 13, 15],
        [3, 4, 7, 14], [2, 5, 13, 15], [2, 3, 4, 5], [1, 6, 13, 15]]
  else
    if k = 2 then
      [[14, 15], [8, 14], [7, 14], [7, 8], [3, 4],
        [1, 14], [1, 7], [1, 3], [1, 2]]
    else
      [[7, 12, 14, 15], [3, 4, 7, 14], [2, 3, 4, 5]]

end Erdos1160
