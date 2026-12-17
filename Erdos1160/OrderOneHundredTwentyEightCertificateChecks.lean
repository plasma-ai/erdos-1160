module

public import Erdos1160.OrderOneHundredTwentyEightGeneratorProducts
public import Erdos1160.OrderOneHundredTwentyEightPrefixCertificate

/-!
# Right-generator lookups for the checked order-128 certificates
-/

@[expose] public section

namespace Erdos1160.Order128RootChart

/-- The stored right-generator product at this parent and root. -/
def rightProducts (c : Order128RootChart) : Fin 64 → Fin c.rank → Fin 64 :=
  let roots := (order64OrbitChart c.parentIndex).nonsplitRoots
  let code := order128PackedGeneratorProduct c.parentIndex (roots.idxOf c.parentRoot)
  c.generatorProduct code

/-- The validity predicate used for the production certificates. -/
abbrev Checked (c : Order128RootChart) : Prop :=
  c.ValidWithPrefixProducts c.rightProducts

end Erdos1160.Order128RootChart
