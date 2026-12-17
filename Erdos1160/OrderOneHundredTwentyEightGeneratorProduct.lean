module

public import Erdos1160.OrderOneHundredTwentyEightCertificateData

/-!
# Right multiplication by the marked generators of an order-64 quotient
-/

@[expose] public section

namespace Erdos1160.Order128RootChart

/-- Read an order-64 label from its packed product with a marked generator. -/
def generatorProduct (chart : Erdos1160.Order128RootChart) (packed : ℕ) (a : Fin 64)
    (g : Fin chart.rank) : Fin 64 :=
  Fin.ofNat 64 (packedField packed 6 (chart.rank * a.val + g.val))

end Erdos1160.Order128RootChart
