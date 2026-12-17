module

public import Erdos1160.OrderEightBinaryCharacters
public import Erdos1160.OrderSixteenMarkedTables
public import Mathlib.Data.Fin.VecNotation

/-!
# Binary character data on the order-sixteen quotient tables

The listed maps take values in the binary field. Values are stored as sixteen
bits indexed by the element labels of the corresponding multiplication table.
-/

@[expose] public section

namespace Erdos1160

/-- A generator list for the chosen words in each quotient table. -/
def order16Generators : Fin 14 → List (Fin 16) :=
  ![
    [1, 8],
    [1],
    [1, 4, 8],
    [1, 4],
    [1, 4],
    [1, 4],
    [1, 4],
    [1, 2, 4, 8],
    [2, 1, 4],
    [1, 2, 4],
    [1, 2, 4],
    [1, 4],
    [1, 4],
    [1, 4]]

/-- The packed binary character codes, ordered by their masks. -/
def order16CharCodes : Fin 14 → List ℕ :=
  ![
    [0, 21930, 43690, 65280],
    [0, 43690],
    [0, 4080, 21930, 23130, 42330, 43690, 61680, 65280],
    [0, 23130, 43690, 61680],
    [0, 23130, 43690, 61680],
    [0, 23130, 43690, 61680],
    [0, 23130, 43690, 61680],
    [0, 4080, 13260, 15420, 21930, 23130, 26214, 27030, 38550, 39270, 42330, 43690, 49980, 52428, 61680, 65280],
    [0, 15420, 23130, 26214, 38550, 43690, 52428, 61680],
    [0, 15420, 23130, 26214, 38550, 43690, 52428, 61680],
    [0, 15420, 23130, 26214, 38550, 43690, 52428, 61680],
    [0, 23130, 43690, 61680],
    [0, 23130, 43690, 61680],
    [0, 23130, 43690, 61680]]

/-- The number of listed binary characters. -/
def order16CharCount (i : Fin 14) : ℕ := (order16CharCodes i).length

/-- The binary character at a given index, evaluated on a quotient label. -/
def order16Char (i : Fin 14) (j : ℕ) (a : Fin 16) : ZMod 2 :=
  packedCharacterBit (((order16CharCodes i)[j]?).getD 0) a.val

end Erdos1160
