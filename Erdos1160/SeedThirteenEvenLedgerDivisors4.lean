module

public import Erdos1160.SeedThirteenEvenLedgerOrders

public section

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
theorem excludedDivisorCertificates4 : ∀ n ∈ excludedEvenOrders4, excludedDivisorsCertificate n := by
  decide +kernel

end Erdos1160.SeedThirteen
