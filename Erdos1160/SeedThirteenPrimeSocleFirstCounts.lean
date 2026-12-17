module

public import Erdos1160.SeedThirteenPrimeSocleCost

public section

open Finset

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem primeSocleDivisors_4284 : primeSocleDivisorCertificate 4284 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem primeSocleDivisors_4368 : primeSocleDivisorCertificate 4368 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem primeSocleDivisors_4560 : primeSocleDivisorCertificate 4560 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem primeSocleDivisors_4704 : primeSocleDivisorCertificate 4704 := by decide +kernel

private def terminals4284 : Finset ℕ := [612].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem terminal_4284 : primeSocleTerminalCertificate 4284 terminals4284 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem charge_4284 :
    ∑ d ∈ terminals4284, primeSocleTerminalCap d * refinedRadicalChiefLiftMultiplier d 3 4284 =
      6317215776 := by decide +kernel

theorem primeSocle_nonsolvable_4284 : gWith (fun G => ¬ Group.IsSolvable G) 4284 ≤ 6317215776 :=
  (cost_of_primeSocleCertificates (by decide) terminals4284 primeSocleDivisors_4284 terminal_4284
    3 (by decide +kernel)).trans_eq charge_4284

private def terminals4368 : Finset ℕ := [168, 336, 1092, 2184].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem terminal_4368 : primeSocleTerminalCertificate 4368 terminals4368 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem charge_4368 :
    ∑ d ∈ terminals4368, primeSocleTerminalCap d * refinedRadicalChiefLiftMultiplier d 5 4368 =
      2659901568 := by decide +kernel

theorem primeSocle_nonsolvable_4368 : gWith (fun G => ¬ Group.IsSolvable G) 4368 ≤ 2659901568 :=
  (cost_of_primeSocleCertificates (by decide) terminals4368 primeSocleDivisors_4368 terminal_4368
    5 (by decide +kernel)).trans_eq charge_4368

private def terminals4560 : Finset ℕ := [60, 120, 2280].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem terminal_4560 : primeSocleTerminalCertificate 4560 terminals4560 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem charge_4560 :
    ∑ d ∈ terminals4560, primeSocleTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 4560 =
      5832192 := by decide +kernel

theorem primeSocle_nonsolvable_4560 : gWith (fun G => ¬ Group.IsSolvable G) 4560 ≤ 5832192 :=
  (cost_of_primeSocleCertificates (by decide) terminals4560 primeSocleDivisors_4560 terminal_4560
    7 (by decide +kernel)).trans_eq charge_4560

private def terminals4704 : Finset ℕ := [168, 336].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem terminal_4704 : primeSocleTerminalCertificate 4704 terminals4704 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem charge_4704 :
    ∑ d ∈ terminals4704, primeSocleTerminalCap d * refinedRadicalChiefLiftMultiplier d 5 4704 =
      13895762313216 := by decide +kernel

theorem primeSocle_nonsolvable_4704 : gWith (fun G => ¬ Group.IsSolvable G) 4704 ≤ 13895762313216 :=
  (cost_of_primeSocleCertificates (by decide) terminals4704 primeSocleDivisors_4704 terminal_4704
    5 (by decide +kernel)).trans_eq charge_4704

end Erdos1160.SeedThirteen
