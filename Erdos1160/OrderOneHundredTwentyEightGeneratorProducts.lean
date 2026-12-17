module

public import Erdos1160.OrderOneHundredTwentyEightGeneratorProductBlock0
public import Erdos1160.OrderOneHundredTwentyEightGeneratorProductBlock1
public import Erdos1160.OrderOneHundredTwentyEightGeneratorProductBlock2
public import Erdos1160.OrderOneHundredTwentyEightGeneratorProductBlock3
public import Erdos1160.OrderOneHundredTwentyEightGeneratorProductBlock4
public import Erdos1160.OrderOneHundredTwentyEightGeneratorProductBlock5
public import Erdos1160.OrderOneHundredTwentyEightGeneratorProductBlock6
public import Erdos1160.OrderOneHundredTwentyEightGeneratorProductBlock7
public import Erdos1160.OrderOneHundredTwentyEightGeneratorProductBlock8

/-!
# Quotient product tables
-/

@[expose] public section

namespace Erdos1160

/-- The packed right-generator product tables at a parent, in order by quotient root. -/
def order128PackedGeneratorProducts (i : Fin 90) : Array ℕ :=
  match i.val with
  | 0 => order128PackedGeneratorProductsParent00
  | 1 => order128PackedGeneratorProductsParent01
  | 2 => order128PackedGeneratorProductsParent02
  | 3 => order128PackedGeneratorProductsParent03
  | 4 => order128PackedGeneratorProductsParent04
  | 5 => order128PackedGeneratorProductsParent05
  | 6 => order128PackedGeneratorProductsParent06
  | 7 => order128PackedGeneratorProductsParent07
  | 8 => order128PackedGeneratorProductsParent08
  | 9 => order128PackedGeneratorProductsParent09
  | 10 => order128PackedGeneratorProductsParent10
  | 11 => order128PackedGeneratorProductsParent11
  | 12 => order128PackedGeneratorProductsParent12
  | 13 => order128PackedGeneratorProductsParent13
  | 14 => order128PackedGeneratorProductsParent14
  | 15 => order128PackedGeneratorProductsParent15
  | 16 => order128PackedGeneratorProductsParent16
  | 17 => order128PackedGeneratorProductsParent17
  | 18 => order128PackedGeneratorProductsParent18
  | 19 => order128PackedGeneratorProductsParent19
  | 20 => order128PackedGeneratorProductsParent20
  | 21 => order128PackedGeneratorProductsParent21
  | 22 => order128PackedGeneratorProductsParent22
  | 23 => order128PackedGeneratorProductsParent23
  | 24 => order128PackedGeneratorProductsParent24
  | 25 => order128PackedGeneratorProductsParent25
  | 26 => order128PackedGeneratorProductsParent26
  | 27 => order128PackedGeneratorProductsParent27
  | 28 => order128PackedGeneratorProductsParent28
  | 29 => order128PackedGeneratorProductsParent29
  | 30 => order128PackedGeneratorProductsParent30
  | 31 => order128PackedGeneratorProductsParent31
  | 32 => order128PackedGeneratorProductsParent32
  | 33 => order128PackedGeneratorProductsParent33
  | 34 => order128PackedGeneratorProductsParent34
  | 35 => order128PackedGeneratorProductsParent35
  | 36 => order128PackedGeneratorProductsParent36
  | 37 => order128PackedGeneratorProductsParent37
  | 38 => order128PackedGeneratorProductsParent38
  | 39 => order128PackedGeneratorProductsParent39
  | 40 => order128PackedGeneratorProductsParent40
  | 41 => order128PackedGeneratorProductsParent41
  | 42 => order128PackedGeneratorProductsParent42
  | 43 => order128PackedGeneratorProductsParent43
  | 44 => order128PackedGeneratorProductsParent44
  | 45 => order128PackedGeneratorProductsParent45
  | 46 => order128PackedGeneratorProductsParent46
  | 47 => order128PackedGeneratorProductsParent47
  | 48 => order128PackedGeneratorProductsParent48
  | 49 => order128PackedGeneratorProductsParent49
  | 50 => order128PackedGeneratorProductsParent50
  | 51 => order128PackedGeneratorProductsParent51
  | 52 => order128PackedGeneratorProductsParent52
  | 53 => order128PackedGeneratorProductsParent53
  | 54 => order128PackedGeneratorProductsParent54
  | 55 => order128PackedGeneratorProductsParent55
  | 56 => order128PackedGeneratorProductsParent56
  | 57 => order128PackedGeneratorProductsParent57
  | 58 => order128PackedGeneratorProductsParent58
  | 59 => order128PackedGeneratorProductsParent59
  | 60 => order128PackedGeneratorProductsParent60
  | 61 => order128PackedGeneratorProductsParent61
  | 62 => order128PackedGeneratorProductsParent62
  | 63 => order128PackedGeneratorProductsParent63
  | 64 => order128PackedGeneratorProductsParent64
  | 65 => order128PackedGeneratorProductsParent65
  | 66 => order128PackedGeneratorProductsParent66
  | 67 => order128PackedGeneratorProductsParent67
  | 68 => order128PackedGeneratorProductsParent68
  | 69 => order128PackedGeneratorProductsParent69
  | 70 => order128PackedGeneratorProductsParent70
  | 71 => order128PackedGeneratorProductsParent71
  | 72 => order128PackedGeneratorProductsParent72
  | 73 => order128PackedGeneratorProductsParent73
  | 74 => order128PackedGeneratorProductsParent74
  | 75 => order128PackedGeneratorProductsParent75
  | 76 => order128PackedGeneratorProductsParent76
  | 77 => order128PackedGeneratorProductsParent77
  | 78 => order128PackedGeneratorProductsParent78
  | 79 => order128PackedGeneratorProductsParent79
  | 80 => order128PackedGeneratorProductsParent80
  | 81 => order128PackedGeneratorProductsParent81
  | 82 => order128PackedGeneratorProductsParent82
  | 83 => order128PackedGeneratorProductsParent83
  | 84 => order128PackedGeneratorProductsParent84
  | 85 => order128PackedGeneratorProductsParent85
  | 86 => order128PackedGeneratorProductsParent86
  | 87 => order128PackedGeneratorProductsParent87
  | 88 => order128PackedGeneratorProductsParent88
  | 89 => order128PackedGeneratorProductsParent89
  | _ => #[]

/-- Return the product table at a given parent and root position. -/
def order128PackedGeneratorProduct (i : Fin 90) (j : ℕ) : ℕ :=
  (order128PackedGeneratorProducts i)[j]!


end Erdos1160
