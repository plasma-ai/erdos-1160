module

public import Erdos1160.CentralChildRootCertificate
public import Erdos1160.CentralChildReferenceMembership
public import Erdos1160.ParentBarPackets
public import Erdos1160.ParentBarCheck00
public import Erdos1160.ParentBarCheck01
public import Erdos1160.ParentBarCheck02
public import Erdos1160.ParentBarCheck03
public import Erdos1160.ParentBarCheck04
public import Erdos1160.ParentBarCheck05
public import Erdos1160.ParentBarCheck06
public import Erdos1160.ParentBarCheck07
public import Erdos1160.ParentBarCheck08
public import Erdos1160.ParentBarCheck09
public import Erdos1160.ParentBarCheck10
public import Erdos1160.ParentBarCheck11
public import Erdos1160.ParentBarCheck12
public import Erdos1160.ParentBarCheck13
public import Erdos1160.ParentBarCheck14
public import Erdos1160.ParentBarCheck15
public import Erdos1160.ParentBarCheck16
public import Erdos1160.ParentBarCheck17
public import Erdos1160.ParentBarCheck18
public import Erdos1160.ParentBarCheck19
public import Erdos1160.ParentBarCheck20
public import Erdos1160.ParentBarCheck21
public import Erdos1160.ParentBarCheck22
public import Erdos1160.ParentBarCheck23
public import Erdos1160.ParentBarCheck24
public import Erdos1160.ParentBarCheck25
public import Erdos1160.ParentBarCheck26
public import Erdos1160.ParentBarCheck27
public import Erdos1160.ParentBarCheck28
public import Erdos1160.ParentBarCheck29
public import Erdos1160.ParentBarCheck30
public import Erdos1160.ParentBarCheck31
public import Erdos1160.ParentBarCheck32
public import Erdos1160.ParentBarCheck33
public import Erdos1160.ParentBarCheck34
public import Erdos1160.ParentBarCheck35
public import Erdos1160.ParentBarCheck36
public import Erdos1160.ParentBarCheck37
public import Erdos1160.ParentBarCheck38
public import Erdos1160.ParentBarCheck39
public import Erdos1160.ParentBarCheck40
public import Erdos1160.ParentBarCheck41
public import Erdos1160.ParentBarCheck42
public import Erdos1160.ParentBarCheck43
public import Erdos1160.ParentBarCheck44
public import Erdos1160.ParentBarCheck45
public import Erdos1160.ParentBarCheck46
public import Erdos1160.ParentBarCheck47
public import Erdos1160.ParentBarCheck48
public import Erdos1160.ParentBarCheck49
public import Erdos1160.ParentBarCheck50
public import Erdos1160.ParentBarCheck51
public import Erdos1160.ParentBarCheck52
public import Erdos1160.ParentBarCheck53
public import Erdos1160.ParentBarCheck54
public import Erdos1160.ParentBarCheck55
public import Erdos1160.ParentBarCheck56
public import Erdos1160.ParentBarCheck57
public import Erdos1160.ParentBarCheck58
public import Erdos1160.ParentBarCheck59
public import Erdos1160.ParentBarCheck60
public import Erdos1160.ParentBarCheck61
public import Erdos1160.ParentBarCheck62
public import Erdos1160.ParentBarCheck63
public import Erdos1160.ParentBarCheck64
public import Erdos1160.ParentBarCheck65
public import Erdos1160.ParentBarCheck66
public import Erdos1160.ParentBarCheck67

public section

namespace Erdos1160.CentralChild

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem parentBarPacket_checked (j : Fin 68) (i : Fin (parentBarPacket j).cycles.size) :
    (parentBarPacket j).Checked i.val := by
  fin_cases j
  · exact parentBarChecked00 i
  · exact parentBarChecked01 i
  · exact parentBarChecked02 i
  · exact parentBarChecked03 i
  · exact parentBarChecked04 i
  · exact parentBarChecked05 i
  · exact parentBarChecked06 i
  · exact parentBarChecked07 i
  · exact parentBarChecked08 i
  · exact parentBarChecked09 i
  · exact parentBarChecked10 i
  · exact parentBarChecked11 i
  · exact parentBarChecked12 i
  · exact parentBarChecked13 i
  · exact parentBarChecked14 i
  · exact parentBarChecked15 i
  · exact parentBarChecked16 i
  · exact parentBarChecked17 i
  · exact parentBarChecked18 i
  · exact parentBarChecked19 i
  · exact parentBarChecked20 i
  · exact parentBarChecked21 i
  · exact parentBarChecked22 i
  · exact parentBarChecked23 i
  · exact parentBarChecked24 i
  · exact parentBarChecked25 i
  · exact parentBarChecked26 i
  · exact parentBarChecked27 i
  · exact parentBarChecked28 i
  · exact parentBarChecked29 i
  · exact parentBarChecked30 i
  · exact parentBarChecked31 i
  · exact parentBarChecked32 i
  · exact parentBarChecked33 i
  · exact parentBarChecked34 i
  · exact parentBarChecked35 i
  · exact parentBarChecked36 i
  · exact parentBarChecked37 i
  · exact parentBarChecked38 i
  · exact parentBarChecked39 i
  · exact parentBarChecked40 i
  · exact parentBarChecked41 i
  · exact parentBarChecked42 i
  · exact parentBarChecked43 i
  · exact parentBarChecked44 i
  · exact parentBarChecked45 i
  · exact parentBarChecked46 i
  · exact parentBarChecked47 i
  · exact parentBarChecked48 i
  · exact parentBarChecked49 i
  · exact parentBarChecked50 i
  · exact parentBarChecked51 i
  · exact parentBarChecked52 i
  · exact parentBarChecked53 i
  · exact parentBarChecked54 i
  · exact parentBarChecked55 i
  · exact parentBarChecked56 i
  · exact parentBarChecked57 i
  · exact parentBarChecked58 i
  · exact parentBarChecked59 i
  · exact parentBarChecked60 i
  · exact parentBarChecked61 i
  · exact parentBarChecked62 i
  · exact parentBarChecked63 i
  · exact parentBarChecked64 i
  · exact parentBarChecked65 i
  · exact parentBarChecked66 i
  · exact parentBarChecked67 i

private def metadata (j : Fin 68) : Prop :=
  (parentBarPacket j).width = RankFourChildKeys.width j ∧ 0 < (parentBarPacket j).width ∧
    (parentBarPacket j).rows = RankFourChildKeys.rows j ∧ (parentBarPacket j).referencesValid = true

private instance (j : Fin 68) : Decidable (metadata j) := by unfold metadata; infer_instance

private theorem meta00 : metadata 0 := by decide +kernel
private theorem meta01 : metadata 1 := by decide +kernel
private theorem meta02 : metadata 2 := by decide +kernel
private theorem meta03 : metadata 3 := by decide +kernel
private theorem meta04 : metadata 4 := by decide +kernel
private theorem meta05 : metadata 5 := by decide +kernel
private theorem meta06 : metadata 6 := by decide +kernel
private theorem meta07 : metadata 7 := by decide +kernel
private theorem meta08 : metadata 8 := by decide +kernel
private theorem meta09 : metadata 9 := by decide +kernel
private theorem meta10 : metadata 10 := by decide +kernel
private theorem meta11 : metadata 11 := by decide +kernel
private theorem meta12 : metadata 12 := by decide +kernel
private theorem meta13 : metadata 13 := by decide +kernel
private theorem meta14 : metadata 14 := by decide +kernel
private theorem meta15 : metadata 15 := by decide +kernel
private theorem meta16 : metadata 16 := by decide +kernel
private theorem meta17 : metadata 17 := by decide +kernel
private theorem meta18 : metadata 18 := by decide +kernel
private theorem meta19 : metadata 19 := by decide +kernel
private theorem meta20 : metadata 20 := by decide +kernel
private theorem meta21 : metadata 21 := by decide +kernel
private theorem meta22 : metadata 22 := by decide +kernel
private theorem meta23 : metadata 23 := by decide +kernel
private theorem meta24 : metadata 24 := by decide +kernel
private theorem meta25 : metadata 25 := by decide +kernel
private theorem meta26 : metadata 26 := by decide +kernel
private theorem meta27 : metadata 27 := by decide +kernel
private theorem meta28 : metadata 28 := by decide +kernel
private theorem meta29 : metadata 29 := by decide +kernel
private theorem meta30 : metadata 30 := by decide +kernel
private theorem meta31 : metadata 31 := by decide +kernel
private theorem meta32 : metadata 32 := by decide +kernel
private theorem meta33 : metadata 33 := by decide +kernel
private theorem meta34 : metadata 34 := by decide +kernel
private theorem meta35 : metadata 35 := by decide +kernel
private theorem meta36 : metadata 36 := by decide +kernel
private theorem meta37 : metadata 37 := by decide +kernel
private theorem meta38 : metadata 38 := by decide +kernel
private theorem meta39 : metadata 39 := by decide +kernel
private theorem meta40 : metadata 40 := by decide +kernel
private theorem meta41 : metadata 41 := by decide +kernel
private theorem meta42 : metadata 42 := by decide +kernel
private theorem meta43 : metadata 43 := by decide +kernel
private theorem meta44 : metadata 44 := by decide +kernel
private theorem meta45 : metadata 45 := by decide +kernel
private theorem meta46 : metadata 46 := by decide +kernel
private theorem meta47 : metadata 47 := by decide +kernel
private theorem meta48 : metadata 48 := by decide +kernel
private theorem meta49 : metadata 49 := by decide +kernel
private theorem meta50 : metadata 50 := by decide +kernel
private theorem meta51 : metadata 51 := by decide +kernel
private theorem meta52 : metadata 52 := by decide +kernel
private theorem meta53 : metadata 53 := by decide +kernel
private theorem meta54 : metadata 54 := by decide +kernel
private theorem meta55 : metadata 55 := by decide +kernel
private theorem meta56 : metadata 56 := by decide +kernel
private theorem meta57 : metadata 57 := by decide +kernel
private theorem meta58 : metadata 58 := by decide +kernel
private theorem meta59 : metadata 59 := by decide +kernel
private theorem meta60 : metadata 60 := by decide +kernel
private theorem meta61 : metadata 61 := by decide +kernel
private theorem meta62 : metadata 62 := by decide +kernel
private theorem meta63 : metadata 63 := by decide +kernel
private theorem meta64 : metadata 64 := by decide +kernel
private theorem meta65 : metadata 65 := by decide +kernel
private theorem meta66 : metadata 66 := by decide +kernel
private theorem meta67 : metadata 67 := by decide +kernel

private theorem metadata_checked (j : Fin 68) : metadata j := by
  fin_cases j
  · exact meta00
  · exact meta01
  · exact meta02
  · exact meta03
  · exact meta04
  · exact meta05
  · exact meta06
  · exact meta07
  · exact meta08
  · exact meta09
  · exact meta10
  · exact meta11
  · exact meta12
  · exact meta13
  · exact meta14
  · exact meta15
  · exact meta16
  · exact meta17
  · exact meta18
  · exact meta19
  · exact meta20
  · exact meta21
  · exact meta22
  · exact meta23
  · exact meta24
  · exact meta25
  · exact meta26
  · exact meta27
  · exact meta28
  · exact meta29
  · exact meta30
  · exact meta31
  · exact meta32
  · exact meta33
  · exact meta34
  · exact meta35
  · exact meta36
  · exact meta37
  · exact meta38
  · exact meta39
  · exact meta40
  · exact meta41
  · exact meta42
  · exact meta43
  · exact meta44
  · exact meta45
  · exact meta46
  · exact meta47
  · exact meta48
  · exact meta49
  · exact meta50
  · exact meta51
  · exact meta52
  · exact meta53
  · exact meta54
  · exact meta55
  · exact meta56
  · exact meta57
  · exact meta58
  · exact meta59
  · exact meta60
  · exact meta61
  · exact meta62
  · exact meta63
  · exact meta64
  · exact meta65
  · exact meta66
  · exact meta67

theorem actual_child_dimension_of_certified_terms
    (ht : ∀ j, RootTermsCertified j (parentBarPacket j)) : RankFourChildKeys.ChildDimensionCertificate :=
  actual_child_dimension_of_bar_packets parentBarPacket (fun j => (metadata_checked j).1)
    (fun j => (metadata_checked j).2.1) (fun j => (metadata_checked j).2.2.1)
    parentBarPacket_checked (fun j => (parentBarPacket j).cycleTerm_mem (metadata_checked j).2.2.2) ht

end Erdos1160.CentralChild
