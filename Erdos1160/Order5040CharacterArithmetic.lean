module

public import Erdos1160.Order5040DegreeArithmetic
public import Erdos1160.Order5040TraceArithmetic

@[expose] public section

namespace Erdos1160

/-- The order-5040 seven-column and involution-trace constraints force the supported
trace mass to be full and the supported degree mass to be eight modulo sixteen. -/
theorem order5040_trace_table (c : ℕ) (R : Multiset CharacterTraceRow)
    (hcdiv : c ∣ 720) (hc6 : 6 ∣ c) (hcpos : 0 < c) (hcle : c ≤ 70)
    (hrows : ∀ r ∈ R, r.1 ≠ 0 ∧ 2 ≤ r.2.1 ∧ r.2.1 ≤ 70 ∧ r.2.1 ∣ 5040 ∧
      (7 : ℤ) ∣ (r.2.1 : ℤ) - r.1 ∧ (4 : ℤ) ∣ r.2.2 - (r.2.1 : ℤ) ∧
      r.2.2.natAbs < r.2.1)
    (hNorm : (R.map fun r => r.1.natAbs ^ 2).sum = 6)
    (hDegreeWeight : (R.map fun r => r.1 * (r.2.1 : ℤ)).sum = -1)
    (hDegreeMass : 1 + (R.map fun r => r.2.1 ^ 2).sum ≤ 5040)
    (hCong : (1 + (R.map fun r => r.2.1 ^ 2).sum) % 49 = 5040 % 49)
    (hTraceWeight : (R.map fun r => r.1 * r.2.2).sum = -1)
    (hTraceMass : 1 + (R.map fun r => r.2.2.natAbs ^ 2).sum ≤ c)
    (hScale : (5040 : ℤ) +
      (R.map fun r => r.1 * r.2.2 ^ 2 * ((5040 / r.2.1 : ℕ) : ℤ)).sum =
        7 * (c : ℤ) ^ 2) :
    1 + (R.map fun r => r.2.2.natAbs ^ 2).sum = c ∧
      (1 + (R.map fun r => r.2.1 ^ 2).sum) % 16 = 8 := by
  obtain ⟨degrees, hd, hD⟩ := order5040_degree_profiles (R.map characterDegreeRow)
    (by
      intro d hm
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hm
      obtain ⟨hw, hd, hle, hdiv, hmod, _, _⟩ := hrows r hr
      exact ⟨hw, hd, hle, hdiv, hmod⟩)
    (by simpa [Multiset.map_map, characterDegreeRow, Function.comp_def] using hNorm)
    (by simpa [Multiset.map_map, characterDegreeRow, Function.comp_def] using hDegreeWeight)
    (by simpa [Multiset.map_map, characterDegreeRow, Function.comp_def] using hDegreeMass)
    (by simpa [Multiset.map_map, characterDegreeRow, Function.comp_def] using hCong)
  obtain ⟨rows, hD', hR⟩ := exists_character_trace_list_of_degree_multiset R degrees hD.symm
  rw [← hR] at hrows hTraceWeight hTraceMass hScale ⊢
  exact order5040_trace_list c rows hcdiv hc6 hcpos hcle
    (by
      change rows.map characterDegreeRow ∈ order5040DegreeProfiles
      rwa [hD'])
    (by
      intro r hr
      obtain ⟨_, _, _, _, _, hmod, habs⟩ := hrows r (by simpa using hr)
      exact ⟨habs, hmod⟩)
    hTraceWeight hTraceMass hScale

end Erdos1160

/-- info: 'Erdos1160.order5040_trace_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order5040_trace_table
