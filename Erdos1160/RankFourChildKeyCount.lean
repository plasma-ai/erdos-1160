module

public import Erdos1160.BinaryEchelonCertificate

/-!
# Counting feasible action characters and kernel squares for a marked child
-/

@[expose] public section

namespace Erdos1160.RankFourChildKeys

/-- The five packed blocks are the four marked action coordinates and the kernel square. -/
def rowBit (width row a i : ℕ) : Bool :=
  BinaryEchelon.bitParity width (a &&& (row >>> (i*width)))

/-- A bit of the resulting mask is one precisely when that key fails the row. -/
def failedMask (width row a : ℕ) : ℕ :=
  (if rowBit width row a 0 then 2863311530 else 0) ^^^
  (if rowBit width row a 1 then 3435973836 else 0) ^^^
  (if rowBit width row a 2 then 4042322160 else 0) ^^^
  (if rowBit width row a 3 then 4278255360 else 0) ^^^
  (if rowBit width row a 4 then 4294901760 else 0)

/-- One bit for each of the 32 action and square keys. -/
def feasibleMask (width : ℕ) (rows : List ℕ) (a : ℕ) : ℕ :=
  4294967295 ^^^ rows.foldl (fun mask row => mask ||| failedMask width row a) 0

def feasibleKeyCount (width : ℕ) (rows : List ℕ) (a : ℕ) : ℕ :=
  (List.range 32).countP ((feasibleMask width rows a).testBit ·)

def dimension (width : ℕ) (rows : List ℕ) (a : ℕ) : ℕ :=
  width + (feasibleKeyCount width rows a).log2 - 1

def weight (width : ℕ) (rows : List ℕ) (a : ℕ) : ℕ :=
  2 ^ (3 * dimension width rows a + 12)

def totalWeight (width : ℕ) (rows : List ℕ) : ℕ :=
  (List.range' 1 (2^width-1)).foldl (fun total a => total + weight width rows a) 0

end Erdos1160.RankFourChildKeys
