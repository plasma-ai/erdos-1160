module

public import Erdos1160.CentralChildRootCertificate
public import Erdos1160.ParentBarPackets
public import Erdos1160.ParentBarProjection00
public import Erdos1160.ParentBarProjection01
public import Erdos1160.ParentBarProjection02
public import Erdos1160.ParentBarProjection03
public import Erdos1160.ParentBarProjection04
public import Erdos1160.ParentBarProjection05
public import Erdos1160.ParentBarProjection06
public import Erdos1160.ParentBarProjection07
public import Erdos1160.ParentBarProjection08
public import Erdos1160.ParentBarProjection09
public import Erdos1160.ParentBarProjection10
public import Erdos1160.ParentBarProjection11
public import Erdos1160.ParentBarProjection12
public import Erdos1160.ParentBarProjection13
public import Erdos1160.ParentBarProjection14
public import Erdos1160.ParentBarProjection15
public import Erdos1160.ParentBarProjection16
public import Erdos1160.ParentBarProjection17
public import Erdos1160.ParentBarProjection18
public import Erdos1160.ParentBarProjection19
public import Erdos1160.ParentBarProjection20
public import Erdos1160.ParentBarProjection21
public import Erdos1160.ParentBarProjection22
public import Erdos1160.ParentBarProjection23
public import Erdos1160.ParentBarProjection24
public import Erdos1160.ParentBarProjection25
public import Erdos1160.ParentBarProjection26
public import Erdos1160.ParentBarProjection27
public import Erdos1160.ParentBarProjection28
public import Erdos1160.ParentBarProjection29
public import Erdos1160.ParentBarProjection30
public import Erdos1160.ParentBarProjection31
public import Erdos1160.ParentBarProjection32
public import Erdos1160.ParentBarProjection33
public import Erdos1160.ParentBarProjection34
public import Erdos1160.ParentBarProjection35
public import Erdos1160.ParentBarProjection36
public import Erdos1160.ParentBarProjection37
public import Erdos1160.ParentBarProjection38
public import Erdos1160.ParentBarProjection39
public import Erdos1160.ParentBarProjection40
public import Erdos1160.ParentBarProjection41
public import Erdos1160.ParentBarProjection42
public import Erdos1160.ParentBarProjection43
public import Erdos1160.ParentBarProjection44
public import Erdos1160.ParentBarProjection45
public import Erdos1160.ParentBarProjection46
public import Erdos1160.ParentBarProjection47
public import Erdos1160.ParentBarProjection48
public import Erdos1160.ParentBarProjection49
public import Erdos1160.ParentBarProjection50
public import Erdos1160.ParentBarProjection51
public import Erdos1160.ParentBarProjection52
public import Erdos1160.ParentBarProjection53
public import Erdos1160.ParentBarProjection54
public import Erdos1160.ParentBarProjection55
public import Erdos1160.ParentBarProjection56
public import Erdos1160.ParentBarProjection57
public import Erdos1160.ParentBarProjection58
public import Erdos1160.ParentBarProjection59
public import Erdos1160.ParentBarProjection60
public import Erdos1160.ParentBarProjection61
public import Erdos1160.ParentBarProjection62
public import Erdos1160.ParentBarProjection63
public import Erdos1160.ParentBarProjection64
public import Erdos1160.ParentBarProjection65
public import Erdos1160.ParentBarProjection66
public import Erdos1160.ParentBarProjection67
import Mathlib.Tactic.FinCases

/-!
# Root membership of the filed parent bar terms
-/

@[expose] public section

namespace Erdos1160.CentralChild

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem exists_projection (j : Fin 68) :
    ∃ S, (parentBarPacket j).Projected S (rankFour64Representative j) := by
  fin_cases j
  · exact ⟨_, parentBarProjected00⟩
  · exact ⟨_, parentBarProjected01⟩
  · exact ⟨_, parentBarProjected02⟩
  · exact ⟨_, parentBarProjected03⟩
  · exact ⟨_, parentBarProjected04⟩
  · exact ⟨_, parentBarProjected05⟩
  · exact ⟨_, parentBarProjected06⟩
  · exact ⟨_, parentBarProjected07⟩
  · exact ⟨_, parentBarProjected08⟩
  · exact ⟨_, parentBarProjected09⟩
  · exact ⟨_, parentBarProjected10⟩
  · exact ⟨_, parentBarProjected11⟩
  · exact ⟨_, parentBarProjected12⟩
  · exact ⟨_, parentBarProjected13⟩
  · exact ⟨_, parentBarProjected14⟩
  · exact ⟨_, parentBarProjected15⟩
  · exact ⟨_, parentBarProjected16⟩
  · exact ⟨_, parentBarProjected17⟩
  · exact ⟨_, parentBarProjected18⟩
  · exact ⟨_, parentBarProjected19⟩
  · exact ⟨_, parentBarProjected20⟩
  · exact ⟨_, parentBarProjected21⟩
  · exact ⟨_, parentBarProjected22⟩
  · exact ⟨_, parentBarProjected23⟩
  · exact ⟨_, parentBarProjected24⟩
  · exact ⟨_, parentBarProjected25⟩
  · exact ⟨_, parentBarProjected26⟩
  · exact ⟨_, parentBarProjected27⟩
  · exact ⟨_, parentBarProjected28⟩
  · exact ⟨_, parentBarProjected29⟩
  · exact ⟨_, parentBarProjected30⟩
  · exact ⟨_, parentBarProjected31⟩
  · exact ⟨_, parentBarProjected32⟩
  · exact ⟨_, parentBarProjected33⟩
  · exact ⟨_, parentBarProjected34⟩
  · exact ⟨_, parentBarProjected35⟩
  · exact ⟨_, parentBarProjected36⟩
  · exact ⟨_, parentBarProjected37⟩
  · exact ⟨_, parentBarProjected38⟩
  · exact ⟨_, parentBarProjected39⟩
  · exact ⟨_, parentBarProjected40⟩
  · exact ⟨_, parentBarProjected41⟩
  · exact ⟨_, parentBarProjected42⟩
  · exact ⟨_, parentBarProjected43⟩
  · exact ⟨_, parentBarProjected44⟩
  · exact ⟨_, parentBarProjected45⟩
  · exact ⟨_, parentBarProjected46⟩
  · exact ⟨_, parentBarProjected47⟩
  · exact ⟨_, parentBarProjected48⟩
  · exact ⟨_, parentBarProjected49⟩
  · exact ⟨_, parentBarProjected50⟩
  · exact ⟨_, parentBarProjected51⟩
  · exact ⟨_, parentBarProjected52⟩
  · exact ⟨_, parentBarProjected53⟩
  · exact ⟨_, parentBarProjected54⟩
  · exact ⟨_, parentBarProjected55⟩
  · exact ⟨_, parentBarProjected56⟩
  · exact ⟨_, parentBarProjected57⟩
  · exact ⟨_, parentBarProjected58⟩
  · exact ⟨_, parentBarProjected59⟩
  · exact ⟨_, parentBarProjected60⟩
  · exact ⟨_, parentBarProjected61⟩
  · exact ⟨_, parentBarProjected62⟩
  · exact ⟨_, parentBarProjected63⟩
  · exact ⟨_, parentBarProjected64⟩
  · exact ⟨_, parentBarProjected65⟩
  · exact ⟨_, parentBarProjected66⟩
  · exact ⟨_, parentBarProjected67⟩

/-- Every filed term on every rank-four root evaluates the actual parent
character and the normalized cocycle in the original free coordinates. -/
theorem parentBar_rootTermsCertified (j : Fin 68) : RootTermsCertified j (parentBarPacket j) := by
  obtain ⟨S, hs⟩ := exists_projection j
  intro hf f hc hn d hd t ht
  exact BarPacket.realizes_of_projected (rankFour64RepresentativePivots_checked j)
    (rankFour64Representative_rank j) hf hs hc hn hd t ht

end Erdos1160.CentralChild

/-- info: 'Erdos1160.CentralChild.parentBar_rootTermsCertified' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CentralChild.parentBar_rootTermsCertified
