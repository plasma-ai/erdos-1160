module

public import Erdos1160.ParentBarData00
public import Erdos1160.ParentBarData01
public import Erdos1160.ParentBarData02
public import Erdos1160.ParentBarData03
public import Erdos1160.ParentBarData04
public import Erdos1160.ParentBarData05
public import Erdos1160.ParentBarData06
public import Erdos1160.ParentBarData07
public import Erdos1160.ParentBarData08
public import Erdos1160.ParentBarData09
public import Erdos1160.ParentBarData10
public import Erdos1160.ParentBarData11
public import Erdos1160.ParentBarData12
public import Erdos1160.ParentBarData13
public import Erdos1160.ParentBarData14
public import Erdos1160.ParentBarData15
public import Erdos1160.ParentBarData16
public import Erdos1160.ParentBarData17
public import Erdos1160.ParentBarData18
public import Erdos1160.ParentBarData19
public import Erdos1160.ParentBarData20
public import Erdos1160.ParentBarData21
public import Erdos1160.ParentBarData22
public import Erdos1160.ParentBarData23
public import Erdos1160.ParentBarData24
public import Erdos1160.ParentBarData25
public import Erdos1160.ParentBarData26
public import Erdos1160.ParentBarData27
public import Erdos1160.ParentBarData28
public import Erdos1160.ParentBarData29
public import Erdos1160.ParentBarData30
public import Erdos1160.ParentBarData31
public import Erdos1160.ParentBarData32
public import Erdos1160.ParentBarData33
public import Erdos1160.ParentBarData34
public import Erdos1160.ParentBarData35
public import Erdos1160.ParentBarData36
public import Erdos1160.ParentBarData37
public import Erdos1160.ParentBarData38
public import Erdos1160.ParentBarData39
public import Erdos1160.ParentBarData40
public import Erdos1160.ParentBarData41
public import Erdos1160.ParentBarData42
public import Erdos1160.ParentBarData43
public import Erdos1160.ParentBarData44
public import Erdos1160.ParentBarData45
public import Erdos1160.ParentBarData46
public import Erdos1160.ParentBarData47
public import Erdos1160.ParentBarData48
public import Erdos1160.ParentBarData49
public import Erdos1160.ParentBarData50
public import Erdos1160.ParentBarData51
public import Erdos1160.ParentBarData52
public import Erdos1160.ParentBarData53
public import Erdos1160.ParentBarData54
public import Erdos1160.ParentBarData55
public import Erdos1160.ParentBarData56
public import Erdos1160.ParentBarData57
public import Erdos1160.ParentBarData58
public import Erdos1160.ParentBarData59
public import Erdos1160.ParentBarData60
public import Erdos1160.ParentBarData61
public import Erdos1160.ParentBarData62
public import Erdos1160.ParentBarData63
public import Erdos1160.ParentBarData64
public import Erdos1160.ParentBarData65
public import Erdos1160.ParentBarData66
public import Erdos1160.ParentBarData67

@[expose] public section

namespace Erdos1160.CentralChild

/-- The obstruction packets follow the sixty-eight checked rank-four order-64 representatives. -/
def parentBarPacket (j : Fin 68) : BarPacket :=
  match j.val with
  | 0 => parentBarData00
  | 1 => parentBarData01
  | 2 => parentBarData02
  | 3 => parentBarData03
  | 4 => parentBarData04
  | 5 => parentBarData05
  | 6 => parentBarData06
  | 7 => parentBarData07
  | 8 => parentBarData08
  | 9 => parentBarData09
  | 10 => parentBarData10
  | 11 => parentBarData11
  | 12 => parentBarData12
  | 13 => parentBarData13
  | 14 => parentBarData14
  | 15 => parentBarData15
  | 16 => parentBarData16
  | 17 => parentBarData17
  | 18 => parentBarData18
  | 19 => parentBarData19
  | 20 => parentBarData20
  | 21 => parentBarData21
  | 22 => parentBarData22
  | 23 => parentBarData23
  | 24 => parentBarData24
  | 25 => parentBarData25
  | 26 => parentBarData26
  | 27 => parentBarData27
  | 28 => parentBarData28
  | 29 => parentBarData29
  | 30 => parentBarData30
  | 31 => parentBarData31
  | 32 => parentBarData32
  | 33 => parentBarData33
  | 34 => parentBarData34
  | 35 => parentBarData35
  | 36 => parentBarData36
  | 37 => parentBarData37
  | 38 => parentBarData38
  | 39 => parentBarData39
  | 40 => parentBarData40
  | 41 => parentBarData41
  | 42 => parentBarData42
  | 43 => parentBarData43
  | 44 => parentBarData44
  | 45 => parentBarData45
  | 46 => parentBarData46
  | 47 => parentBarData47
  | 48 => parentBarData48
  | 49 => parentBarData49
  | 50 => parentBarData50
  | 51 => parentBarData51
  | 52 => parentBarData52
  | 53 => parentBarData53
  | 54 => parentBarData54
  | 55 => parentBarData55
  | 56 => parentBarData56
  | 57 => parentBarData57
  | 58 => parentBarData58
  | 59 => parentBarData59
  | 60 => parentBarData60
  | 61 => parentBarData61
  | 62 => parentBarData62
  | 63 => parentBarData63
  | 64 => parentBarData64
  | 65 => parentBarData65
  | 66 => parentBarData66
  | _ => parentBarData67

end Erdos1160.CentralChild
