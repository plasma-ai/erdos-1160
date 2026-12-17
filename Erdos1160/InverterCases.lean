module

public import Erdos1160.ForcedInverter

/-! # Self-centralizing Sylow subgroups with an even group of multipliers -/

@[expose] public section

namespace Erdos1160.CharacterRows

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem seven_18144 : ForcedInverter 18144 7 2592 2 0 0 := by decide +kernel
theorem thirteen_19656 : ForcedInverter 19656 13 1512 4 28 27 := by decide +kernel
theorem thirteen_22464 : ForcedInverter 22464 13 1728 12 27 64 := by decide +kernel
theorem thirteen_23400 : ForcedInverter 23400 13 1800 6 0 0 := by decide +kernel
theorem nineteen_23940 : ForcedInverter 23940 19 1260 6 0 0 := by decide +kernel

end Erdos1160.CharacterRows
