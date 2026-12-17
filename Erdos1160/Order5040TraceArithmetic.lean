module

public import Erdos1160.Order5040DegreeProfiles
public import Erdos1160.CharacterTraceLists
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Erdos1160

private def traceWeight (rows : List CharacterTraceRow) : ℤ :=
  (rows.map fun r => r.1 * r.2.2).sum

private def traceScaledMoment (rows : List CharacterTraceRow) : ℤ :=
  5040 + (rows.map fun r => r.1 * r.2.2 ^ 2 * ((5040 / r.2.1 : ℕ) : ℤ)).sum

private def degreeMass (rows : List CharacterTraceRow) : ℕ :=
  1 + (rows.map fun r => r.2.1 ^ 2).sum

private def centralizerSizes : List ℕ := [6, 12, 18, 24, 30, 36, 48, 60]

private theorem mem_centralizerSizes_aux (c : Fin 71) :
    (c : ℕ) ∣ 720 → 6 ∣ (c : ℕ) → 0 < (c : ℕ) → (c : ℕ) ∈ centralizerSizes := by
  fin_cases c <;> decide +kernel

private theorem mem_centralizerSizes {c : ℕ}
    (hcdiv : c ∣ 720) (hc6 : 6 ∣ c) (hcpos : 0 < c) (hcle : c ≤ 70) :
    c ∈ centralizerSizes :=
  mem_centralizerSizes_aux ⟨c, by omega⟩ hcdiv hc6 hcpos

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1600000 in
private theorem characterTraceLists_result (i : Fin order5040DegreeProfiles.length) :
    ∀ c ∈ centralizerSizes, ∀ rows ∈ characterTraceLists (c - 1) order5040DegreeProfiles[i],
      traceWeight rows = -1 → traceScaledMoment rows = 7 * (c : ℤ) ^ 2 →
      1 + characterTraceMass rows = c ∧ degreeMass rows % 16 = 8 := by
  fin_cases i <;> decide +kernel

/-- The supported involution traces exhaust their column, and the supported degrees have
squared mass eight modulo sixteen. -/
theorem order5040_trace_list (c : ℕ) (rows : List CharacterTraceRow)
    (hcdiv : c ∣ 720) (hc6 : 6 ∣ c) (hcpos : 0 < c) (hcle : c ≤ 70)
    (hprofile : rows.map (fun r => (r.1, r.2.1)) ∈ order5040DegreeProfiles)
    (hrows : ∀ r ∈ rows, r.2.2.natAbs < r.2.1 ∧ (4 : ℤ) ∣ r.2.2 - (r.2.1 : ℤ))
    (hweight : (rows.map fun r => r.1 * r.2.2).sum = -1)
    (hmass : 1 + (rows.map fun r => r.2.2.natAbs ^ 2).sum ≤ c)
    (hmoment : (5040 : ℤ) +
      (rows.map fun r => r.1 * r.2.2 ^ 2 * ((5040 / r.2.1 : ℕ) : ℤ)).sum =
        7 * (c : ℤ) ^ 2) :
    1 + (rows.map fun r => r.2.2.natAbs ^ 2).sum = c ∧
      (1 + (rows.map fun r => r.2.1 ^ 2).sum) % 16 = 8 := by
  change rows.map characterDegreeRow ∈ order5040DegreeProfiles at hprofile
  obtain ⟨i, hilt, hi⟩ := List.mem_iff_getElem.mp hprofile
  have hmass' : characterTraceMass rows ≤ c - 1 := by
    change 1 + characterTraceMass rows ≤ c at hmass
    omega
  have hmem := mem_characterTraceLists (c - 1) rows (by omega) hmass' hrows
  rw [← hi] at hmem
  exact characterTraceLists_result ⟨i, hilt⟩ c (mem_centralizerSizes hcdiv hc6 hcpos hcle) rows hmem hweight hmoment

end Erdos1160
