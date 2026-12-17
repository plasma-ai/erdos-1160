module

public import Erdos1160.OrderSixteenOuterSpanData

@[expose] public section

namespace Erdos1160.OrderSixteenOuterData

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
instance sortedOuterCertificateModel5 : SortedOuterCertificate (5 : Fin 9) where
  products := by decide +kernel
  charts := by decide +kernel

end Erdos1160.OrderSixteenOuterData
