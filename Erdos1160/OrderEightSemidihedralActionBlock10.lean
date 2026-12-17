module

import all Erdos1160.OrderEightSemidihedralActionValidation

/-!
# Semidihedral action witness block 10
-/

@[expose] public section

namespace Erdos1160

private def ValidBlock (r : Fin 24) : Prop :=
  RowValid (rowBlock 10 r) ∧ RowRelabeled (rowBlock 10 r)

private instance (r : Fin 24) : Decidable (ValidBlock r) := by
  unfold ValidBlock
  infer_instance

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem sd16_block_10 : ∀ r : Fin 24, ValidBlock r := by
  decide +kernel

end Erdos1160
