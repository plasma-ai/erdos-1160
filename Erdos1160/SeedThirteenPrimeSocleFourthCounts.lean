module

public import Erdos1160.SeedThirteenPrimeSocleCost

public section

open Finset

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem primeSocleDivisors_7260 : primeSocleDivisorCertificate 7260 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem primeSocleDivisors_7344 : primeSocleDivisorCertificate 7344 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem primeSocleDivisors_7728 : primeSocleDivisorCertificate 7728 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem primeSocleDivisors_7956 : primeSocleDivisorCertificate 7956 := by decide +kernel

private def terminals7260 : Finset ℕ := [60, 660].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem terminal_7260 : primeSocleTerminalCertificate 7260 terminals7260 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem charge_7260 :
    ∑ d ∈ terminals7260, primeSocleTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 7260 =
      5227260 := by decide +kernel

theorem primeSocle_nonsolvable_7260 : gWith (fun G => ¬ Group.IsSolvable G) 7260 ≤ 5227260 :=
  (cost_of_primeSocleCertificates (by decide) terminals7260 primeSocleDivisors_7260 terminal_7260
    7 (by decide +kernel)).trans_eq charge_7260

private def terminals7344 : Finset ℕ := [612, 1224, 2448].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem terminal_7344 : primeSocleTerminalCertificate 7344 terminals7344 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem charge_7344 :
    ∑ d ∈ terminals7344, primeSocleTerminalCap d * refinedRadicalChiefLiftMultiplier d 4 7344 =
      315403002648576 := by decide +kernel

theorem primeSocle_nonsolvable_7344 : gWith (fun G => ¬ Group.IsSolvable G) 7344 ≤ 315403002648576 :=
  (cost_of_primeSocleCertificates (by decide) terminals7344 primeSocleDivisors_7344 terminal_7344
    4 (by decide +kernel)).trans_eq charge_7344

private def terminals7728 : Finset ℕ := [168, 336].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem terminal_7728 : primeSocleTerminalCertificate 7728 terminals7728 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem charge_7728 :
    ∑ d ∈ terminals7728, primeSocleTerminalCap d * refinedRadicalChiefLiftMultiplier d 6 7728 =
      76696704 := by decide +kernel

theorem primeSocle_nonsolvable_7728 : gWith (fun G => ¬ Group.IsSolvable G) 7728 ≤ 76696704 :=
  (cost_of_primeSocleCertificates (by decide) terminals7728 primeSocleDivisors_7728 terminal_7728
    6 (by decide +kernel)).trans_eq charge_7728

private def terminals7956 : Finset ℕ := [612].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem terminal_7956 : primeSocleTerminalCertificate 7956 terminals7956 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem charge_7956 :
    ∑ d ∈ terminals7956, primeSocleTerminalCap d * refinedRadicalChiefLiftMultiplier d 4 7956 =
      6317215776 := by decide +kernel

theorem primeSocle_nonsolvable_7956 : gWith (fun G => ¬ Group.IsSolvable G) 7956 ≤ 6317215776 :=
  (cost_of_primeSocleCertificates (by decide) terminals7956 primeSocleDivisors_7956 terminal_7956
    4 (by decide +kernel)).trans_eq charge_7956

end Erdos1160.SeedThirteen
