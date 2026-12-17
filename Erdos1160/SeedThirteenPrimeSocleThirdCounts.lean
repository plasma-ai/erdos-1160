module

public import Erdos1160.SeedThirteenPrimeSocleCost

public section

open Finset

namespace Erdos1160.SeedThirteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem primeSocleDivisors_6120 : primeSocleDivisorCertificate 6120 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem primeSocleDivisors_6552 : primeSocleDivisorCertificate 6552 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem primeSocleDivisors_6732 : primeSocleDivisorCertificate 6732 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem primeSocleDivisors_6960 : primeSocleDivisorCertificate 6960 := by decide +kernel

private def terminals6120 : Finset ℕ := [60, 120, 360, 612, 1224].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem terminal_6120 : primeSocleTerminalCertificate 6120 terminals6120 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem charge_6120 :
    ∑ d ∈ terminals6120, primeSocleTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 6120 =
      253634231952 := by decide +kernel

theorem primeSocle_nonsolvable_6120 : gWith (fun G => ¬ Group.IsSolvable G) 6120 ≤ 253634231952 :=
  (cost_of_primeSocleCertificates (by decide) terminals6120 primeSocleDivisors_6120 terminal_6120
    7 (by decide +kernel)).trans_eq charge_6120

private def terminals6552 : Finset ℕ := [168, 504, 1092, 2184].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem terminal_6552 : primeSocleTerminalCertificate 6552 terminals6552 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem charge_6552 :
    ∑ d ∈ terminals6552, primeSocleTerminalCap d * refinedRadicalChiefLiftMultiplier d 6 6552 =
      1422002880 := by decide +kernel

theorem primeSocle_nonsolvable_6552 : gWith (fun G => ¬ Group.IsSolvable G) 6552 ≤ 1422002880 :=
  (cost_of_primeSocleCertificates (by decide) terminals6552 primeSocleDivisors_6552 terminal_6552
    6 (by decide +kernel)).trans_eq charge_6552

private def terminals6732 : Finset ℕ := [612].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem terminal_6732 : primeSocleTerminalCertificate 6732 terminals6732 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem charge_6732 :
    ∑ d ∈ terminals6732, primeSocleTerminalCap d * refinedRadicalChiefLiftMultiplier d 4 6732 =
      6317215776 := by decide +kernel

theorem primeSocle_nonsolvable_6732 : gWith (fun G => ¬ Group.IsSolvable G) 6732 ≤ 6317215776 :=
  (cost_of_primeSocleCertificates (by decide) terminals6732 primeSocleDivisors_6732 terminal_6732
    4 (by decide +kernel)).trans_eq charge_6732

private def terminals6960 : Finset ℕ := [60, 120, 3480].toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem terminal_6960 : primeSocleTerminalCertificate 6960 terminals6960 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem charge_6960 :
    ∑ d ∈ terminals6960, primeSocleTerminalCap d * refinedRadicalChiefLiftMultiplier d 7 6960 =
      7939584 := by decide +kernel

theorem primeSocle_nonsolvable_6960 : gWith (fun G => ¬ Group.IsSolvable G) 6960 ≤ 7939584 :=
  (cost_of_primeSocleCertificates (by decide) terminals6960 primeSocleDivisors_6960 terminal_6960
    7 (by decide +kernel)).trans_eq charge_6960

end Erdos1160.SeedThirteen
