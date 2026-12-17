module

public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock00
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock01
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock02
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock03
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock04
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock05
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock06
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock07
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock08
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock09
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock10
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock11
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock12
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock13
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock14
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock15
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock16
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock17
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock18
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock19
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock20
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock21
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock22
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock23
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock24
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock25
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock26
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock27
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock28
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock29
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock30
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock31
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock32
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock33
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock34
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock35
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock36
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock37
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock38
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock39
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock40
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock41
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock42
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock43
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock44
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock45
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock46
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock47
public import Erdos1160.OrderOneHundredTwentyEightCertificateBlock48

/-!
# Order-128 extension certificates
-/

@[expose] public section

namespace Erdos1160

/-- Return one block of at most 22 charts. -/
def order128CertificateBlock (i : Fin 49) : Array Order128RootChart :=
  match i.val with
  | 0 => order128CertificateBlock00
  | 1 => order128CertificateBlock01
  | 2 => order128CertificateBlock02
  | 3 => order128CertificateBlock03
  | 4 => order128CertificateBlock04
  | 5 => order128CertificateBlock05
  | 6 => order128CertificateBlock06
  | 7 => order128CertificateBlock07
  | 8 => order128CertificateBlock08
  | 9 => order128CertificateBlock09
  | 10 => order128CertificateBlock10
  | 11 => order128CertificateBlock11
  | 12 => order128CertificateBlock12
  | 13 => order128CertificateBlock13
  | 14 => order128CertificateBlock14
  | 15 => order128CertificateBlock15
  | 16 => order128CertificateBlock16
  | 17 => order128CertificateBlock17
  | 18 => order128CertificateBlock18
  | 19 => order128CertificateBlock19
  | 20 => order128CertificateBlock20
  | 21 => order128CertificateBlock21
  | 22 => order128CertificateBlock22
  | 23 => order128CertificateBlock23
  | 24 => order128CertificateBlock24
  | 25 => order128CertificateBlock25
  | 26 => order128CertificateBlock26
  | 27 => order128CertificateBlock27
  | 28 => order128CertificateBlock28
  | 29 => order128CertificateBlock29
  | 30 => order128CertificateBlock30
  | 31 => order128CertificateBlock31
  | 32 => order128CertificateBlock32
  | 33 => order128CertificateBlock33
  | 34 => order128CertificateBlock34
  | 35 => order128CertificateBlock35
  | 36 => order128CertificateBlock36
  | 37 => order128CertificateBlock37
  | 38 => order128CertificateBlock38
  | 39 => order128CertificateBlock39
  | 40 => order128CertificateBlock40
  | 41 => order128CertificateBlock41
  | 42 => order128CertificateBlock42
  | 43 => order128CertificateBlock43
  | 44 => order128CertificateBlock44
  | 45 => order128CertificateBlock45
  | 46 => order128CertificateBlock46
  | 47 => order128CertificateBlock47
  | 48 => order128CertificateBlock48
  | _ => #[]

/-- Look up a certificate by its index in the source list. -/
def order128Certificate (i : Fin 1060) : Order128RootChart :=
  let block := order128CertificateBlock (Fin.ofNat 49 (i.val / 22))
  block[i.val % 22]!

def order128CertificateParentOffsets : Array ℕ := #[
  0, 9, 14, 17, 22, 30, 35, 40, 41, 61, 85, 101, 110, 119, 128, 140, 146, 158,
  170, 175, 178, 186, 202, 205, 210, 215, 224, 227, 251, 262, 269, 280, 285, 294, 302, 307,
  311, 320, 325, 328, 337, 370, 406, 431, 448, 462, 474, 493, 519, 536, 559, 576, 599, 618,
  642, 659, 670, 686, 706, 723, 733, 759, 773, 782, 796, 822, 839, 859, 866, 883, 895, 900,
  906, 923, 939, 948, 953, 959, 976, 987, 992, 995, 1012, 1015, 1026, 1031, 1034, 1039, 1050, 1055,
  1060
]

/-- The count of order-128 charts over a given order-64 parent chart. -/
def order128CertificateParentCount (i : Fin 90) : ℕ :=
  order128CertificateParentOffsets[i.val + 1]! - order128CertificateParentOffsets[i.val]!

/-- The order-128 chart over the given parent and position in its root list. -/
def order128CertificateForRoot (i : Fin 90) (j : Fin (order128CertificateParentCount i)) :
    Order128RootChart :=
  order128Certificate (Fin.ofNat 1060 (order128CertificateParentOffsets[i.val]! + j.val))


end Erdos1160
