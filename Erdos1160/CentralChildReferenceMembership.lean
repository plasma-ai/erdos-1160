module

public import Erdos1160.CentralChildBarPacket

@[expose] public section

namespace Erdos1160.CentralChild

def BarPacket.referencesValid (D : BarPacket) : Bool :=
  D.cycles.toList.all fun row => row.2.all fun j => j < D.terms.size

theorem BarPacket.cycleTerm_mem (D : BarPacket) (h : D.referencesValid = true)
    (i : Fin D.cycles.size) (t : BarTerm) (ht : t ∈ D.cycleTerms i.val) : t ∈ D.terms := by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp ht
  have hrow : D.cycles[i.val]! ∈ D.cycles.toList := by
    rw [getElem!_pos D.cycles i.val i.isLt]
    simpa only [Array.mem_toList_iff] using Array.getElem_mem (xs := D.cycles) i.isLt
  have hbound : k < D.terms.size := of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp h _ hrow) k hk)
  rw [getElem!_pos D.terms k hbound]
  exact Array.getElem_mem hbound

end Erdos1160.CentralChild
