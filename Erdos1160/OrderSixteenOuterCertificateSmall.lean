module

public import Erdos1160.OrderSixteenOuterSpanData

@[expose] public section

namespace Erdos1160.OrderSixteenOuterData

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
instance sortedOuterCertificateModel0 : SortedOuterCertificate (0 : Fin 9) where
  products := by decide +kernel
  charts := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
instance sortedOuterCertificateModel1 : SortedOuterCertificate (1 : Fin 9) where
  products := by decide +kernel
  charts := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
instance sortedOuterCertificateModel2 : SortedOuterCertificate (2 : Fin 9) where
  products := by decide +kernel
  charts := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
instance sortedOuterCertificateModel6 : SortedOuterCertificate (6 : Fin 9) where
  products := by decide +kernel
  charts := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
instance sortedOuterCertificateModel7 : SortedOuterCertificate (7 : Fin 9) where
  products := by decide +kernel
  charts := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
instance sortedOuterCertificateModel8 : SortedOuterCertificate (8 : Fin 9) where
  products := by decide +kernel
  charts := by decide +kernel

end Erdos1160.OrderSixteenOuterData
