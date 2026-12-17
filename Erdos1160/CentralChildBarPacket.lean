module

public import Erdos1160.CentralChildBarCycle

/-!
# Indexed certificates for the parent bar equations
-/

@[expose] public section

namespace Erdos1160.CentralChild

/-- A root shares its labeled triples among all the certified cycles. -/
structure BarPacket where
  width : ℕ
  terms : Array BarTerm
  cycles : Array (ℕ × List ℕ)
  deriving Inhabited

def BarPacket.cycleTerms (D : BarPacket) (i : ℕ) : List BarTerm :=
  (D.cycles[i]!.2).map fun j => D.terms[j]!

def BarPacket.rows (D : BarPacket) : List ℕ := D.cycles.toList.map Prod.fst

def splitMask (n r : ℕ) (i : Fin 5) : ℕ := (r >>> (n * i.val)) % 2 ^ n

def BarPacket.Checked (D : BarPacket) (i : ℕ) : Prop :=
  BarCycleChecked D.width (D.cycleTerms i) (splitMask D.width D.cycles[i]!.1)

instance (D : BarPacket) (i : ℕ) : Decidable (D.Checked i) := by
  unfold BarPacket.Checked BarCycleChecked
  infer_instance

end Erdos1160.CentralChild
