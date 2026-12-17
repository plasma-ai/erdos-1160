module

public import Erdos1160.RankFourChildKeyPlanes
public import Erdos1160.RankFourChildPlaneData

/-!
# Checking the assignment masks and weights of the sixty-eight marked roots
-/

@[expose] public section

namespace Erdos1160.RankFourChildKeys

set_option maxRecDepth 16000
set_option maxHeartbeats 0

/-- The assignment masks agree with the obstruction rows for every key, and
the corresponding three-step charge agrees with the displayed parent weight. -/
def CheckedWeight (j : Fin 68) : Prop :=
  (∀ k : Fin 32, (planes j)[k.val]! = keyPlane (width j) (rows j) k.val) ∧
    planeTotal (width j) (planes j) = rootWeight j

instance (j : Fin 68) : Decidable (CheckedWeight j) := inferInstanceAs (Decidable (_ ∧ _))

private theorem checked00 : CheckedWeight 0 := by decide +kernel
private theorem checked01 : CheckedWeight 1 := by decide +kernel
private theorem checked02 : CheckedWeight 2 := by decide +kernel
private theorem checked03 : CheckedWeight 3 := by decide +kernel
private theorem checked04 : CheckedWeight 4 := by decide +kernel
private theorem checked05 : CheckedWeight 5 := by decide +kernel
private theorem checked06 : CheckedWeight 6 := by decide +kernel
private theorem checked07 : CheckedWeight 7 := by decide +kernel
private theorem checked08 : CheckedWeight 8 := by decide +kernel
private theorem checked09 : CheckedWeight 9 := by decide +kernel
private theorem checked10 : CheckedWeight 10 := by decide +kernel
private theorem checked11 : CheckedWeight 11 := by decide +kernel
private theorem checked12 : CheckedWeight 12 := by decide +kernel
private theorem checked13 : CheckedWeight 13 := by decide +kernel
private theorem checked14 : CheckedWeight 14 := by decide +kernel
private theorem checked15 : CheckedWeight 15 := by decide +kernel
private theorem checked16 : CheckedWeight 16 := by decide +kernel
private theorem checked17 : CheckedWeight 17 := by decide +kernel
private theorem checked18 : CheckedWeight 18 := by decide +kernel
private theorem checked19 : CheckedWeight 19 := by decide +kernel
private theorem checked20 : CheckedWeight 20 := by decide +kernel
private theorem checked21 : CheckedWeight 21 := by decide +kernel
private theorem checked22 : CheckedWeight 22 := by decide +kernel
private theorem checked23 : CheckedWeight 23 := by decide +kernel
private theorem checked24 : CheckedWeight 24 := by decide +kernel
private theorem checked25 : CheckedWeight 25 := by decide +kernel
private theorem checked26 : CheckedWeight 26 := by decide +kernel
private theorem checked27 : CheckedWeight 27 := by decide +kernel
private theorem checked28 : CheckedWeight 28 := by decide +kernel
private theorem checked29 : CheckedWeight 29 := by decide +kernel
private theorem checked30 : CheckedWeight 30 := by decide +kernel
private theorem checked31 : CheckedWeight 31 := by decide +kernel
private theorem checked32 : CheckedWeight 32 := by decide +kernel
private theorem checked33 : CheckedWeight 33 := by decide +kernel
private theorem checked34 : CheckedWeight 34 := by decide +kernel
private theorem checked35 : CheckedWeight 35 := by decide +kernel
private theorem checked36 : CheckedWeight 36 := by decide +kernel
private theorem checked37 : CheckedWeight 37 := by decide +kernel
private theorem checked38 : CheckedWeight 38 := by decide +kernel
private theorem checked39 : CheckedWeight 39 := by decide +kernel
private theorem checked40 : CheckedWeight 40 := by decide +kernel
private theorem checked41 : CheckedWeight 41 := by decide +kernel
private theorem checked42 : CheckedWeight 42 := by decide +kernel
private theorem checked43 : CheckedWeight 43 := by decide +kernel
private theorem checked44 : CheckedWeight 44 := by decide +kernel
private theorem checked45 : CheckedWeight 45 := by decide +kernel
private theorem checked46 : CheckedWeight 46 := by decide +kernel
private theorem checked47 : CheckedWeight 47 := by decide +kernel
private theorem checked48 : CheckedWeight 48 := by decide +kernel
private theorem checked49 : CheckedWeight 49 := by decide +kernel
private theorem checked50 : CheckedWeight 50 := by decide +kernel
private theorem checked51 : CheckedWeight 51 := by decide +kernel
private theorem checked52 : CheckedWeight 52 := by decide +kernel
private theorem checked53 : CheckedWeight 53 := by decide +kernel
private theorem checked54 : CheckedWeight 54 := by decide +kernel
private theorem checked55 : CheckedWeight 55 := by decide +kernel
private theorem checked56 : CheckedWeight 56 := by decide +kernel
private theorem checked57 : CheckedWeight 57 := by decide +kernel
private theorem checked58 : CheckedWeight 58 := by decide +kernel
private theorem checked59 : CheckedWeight 59 := by decide +kernel
private theorem checked60 : CheckedWeight 60 := by decide +kernel
private theorem checked61 : CheckedWeight 61 := by decide +kernel
private theorem checked62 : CheckedWeight 62 := by decide +kernel
private theorem checked63 : CheckedWeight 63 := by decide +kernel
private theorem checked64 : CheckedWeight 64 := by decide +kernel
private theorem checked65 : CheckedWeight 65 := by decide +kernel
private theorem checked66 : CheckedWeight 66 := by decide +kernel
private theorem checked67 : CheckedWeight 67 := by decide +kernel

theorem all_weights_checked (j : Fin 68) : CheckedWeight j := by
  fin_cases j
  · exact checked00
  · exact checked01
  · exact checked02
  · exact checked03
  · exact checked04
  · exact checked05
  · exact checked06
  · exact checked07
  · exact checked08
  · exact checked09
  · exact checked10
  · exact checked11
  · exact checked12
  · exact checked13
  · exact checked14
  · exact checked15
  · exact checked16
  · exact checked17
  · exact checked18
  · exact checked19
  · exact checked20
  · exact checked21
  · exact checked22
  · exact checked23
  · exact checked24
  · exact checked25
  · exact checked26
  · exact checked27
  · exact checked28
  · exact checked29
  · exact checked30
  · exact checked31
  · exact checked32
  · exact checked33
  · exact checked34
  · exact checked35
  · exact checked36
  · exact checked37
  · exact checked38
  · exact checked39
  · exact checked40
  · exact checked41
  · exact checked42
  · exact checked43
  · exact checked44
  · exact checked45
  · exact checked46
  · exact checked47
  · exact checked48
  · exact checked49
  · exact checked50
  · exact checked51
  · exact checked52
  · exact checked53
  · exact checked54
  · exact checked55
  · exact checked56
  · exact checked57
  · exact checked58
  · exact checked59
  · exact checked60
  · exact checked61
  · exact checked62
  · exact checked63
  · exact checked64
  · exact checked65
  · exact checked66
  · exact checked67

theorem totalWeight_eq_rootWeight (j : Fin 68) : totalWeight (width j) (rows j) = rootWeight j :=
  (totalWeight_eq_planeTotal _ _ _ (all_weights_checked j).1).trans (all_weights_checked j).2

theorem sum_rootWeight : (∑ j : Fin 68, rootWeight j) = 71603384066506752 := by
  decide +kernel

end Erdos1160.RankFourChildKeys
