module

public import Erdos1160.SeedThirteenPrimeSocleCost

public section

open Finset

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem primeSocleDivisors_4860 : primeSocleDivisorCertificate 4860 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem primeSocleDivisors_5280 : primeSocleDivisorCertificate 5280 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem primeSocleDivisors_5508 : primeSocleDivisorCertificate 5508 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem primeSocleDivisors_5544 : primeSocleDivisorCertificate 5544 := by decide +kernel

private def terminals4860 : Finset ℕ := [60].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem terminal_4860 : primeSocleTerminalCertificate 4860 terminals4860 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem charge_4860 :
    ∑ d ∈ terminals4860, primeSocleTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 4860 =
      2163781168236 := by decide +kernel

theorem primeSocle_nonsolvable_4860 : gWith (fun G => ¬ Group.IsSolvable G) 4860 ≤ 2163781168236 :=
  (cost_of_primeSocleCertificates (by decide) terminals4860 primeSocleDivisors_4860 terminal_4860
    7 (by decide +kernel)).trans_eq charge_4860

private def terminals5280 : Finset ℕ := [60, 120, 660, 1320].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem terminal_5280 : primeSocleTerminalCertificate 5280 terminals5280 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem charge_5280 :
    ∑ d ∈ terminals5280, primeSocleTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 5280 =
      2858402152022016 := by decide +kernel

theorem primeSocle_nonsolvable_5280 : gWith (fun G => ¬ Group.IsSolvable G) 5280 ≤ 2858402152022016 :=
  (cost_of_primeSocleCertificates (by decide) terminals5280 primeSocleDivisors_5280 terminal_5280
    7 (by decide +kernel)).trans_eq charge_5280

private def terminals5508 : Finset ℕ := [612].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem terminal_5508 : primeSocleTerminalCertificate 5508 terminals5508 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem charge_5508 :
    ∑ d ∈ terminals5508, primeSocleTerminalCap d * refinedRadicalChiefLiftMultiplier d 4 5508 =
      7856015218848 := by decide +kernel

theorem primeSocle_nonsolvable_5508 : gWith (fun G => ¬ Group.IsSolvable G) 5508 ≤ 7856015218848 :=
  (cost_of_primeSocleCertificates (by decide) terminals5508 primeSocleDivisors_5508 terminal_5508
    4 (by decide +kernel)).trans_eq charge_5508

private def terminals5544 : Finset ℕ := [168, 504].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem terminal_5544 : primeSocleTerminalCertificate 5544 terminals5544 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem charge_5544 :
    ∑ d ∈ terminals5544, primeSocleTerminalCap d * refinedRadicalChiefLiftMultiplier d 6 5544 =
      463014720 := by decide +kernel

theorem primeSocle_nonsolvable_5544 : gWith (fun G => ¬ Group.IsSolvable G) 5544 ≤ 463014720 :=
  (cost_of_primeSocleCertificates (by decide) terminals5544 primeSocleDivisors_5544 terminal_5544
    6 (by decide +kernel)).trans_eq charge_5544

end Erdos1160.SeedThirteen
