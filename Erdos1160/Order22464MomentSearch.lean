module

public import Erdos1160.CommonMoments

/-! # The moment equations at order 22464 with degrees three and 144 excluded -/

@[expose] public section

namespace Erdos1160.CharacterRows

set_option maxHeartbeats 18000000
set_option maxRecDepth 12288

theorem moment_search_22464_eq_false :
    degreeSearch 22464 13 12 (fun _ => true)
      (degreePairs (((degreeTable 22464).erase 3).erase 144) 13 12)
      12 0 12 (-1) [] = false := by
  decide +kernel

end Erdos1160.CharacterRows
