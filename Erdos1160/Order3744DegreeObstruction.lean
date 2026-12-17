module

public import Erdos1160.CharacterDegreeEdges
import Mathlib.NumberTheory.Divisors

@[expose] public section

open Finset

namespace Erdos1160.Order3744

private theorem degree_pair {a : ℕ} (ha : IsDegreeEdgeStart 3744 a) :
    a = 2 ∨ a = 3 ∨ a = 8 ∨ a = 12 := by
  obtain ⟨hmin, hdiv, hnext⟩ := ha
  have hmem : a ∈ (3744 : ℕ).divisors.filter (fun x => 2 ≤ x ∧ x + 1 ∣ 3744) :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, by decide⟩, hmin, hnext⟩
  have hset : (3744 : ℕ).divisors.filter (fun x => 2 ≤ x ∧ x + 1 ∣ 3744) =
      {2, 3, 8, 12} := by decide +kernel
  simpa only [hset, mem_insert, mem_singleton] using hmem

def degreeEdgeObstruction : DegreeEdgeObstruction 3744 13 6 where
  source := 3
  fiber := 5
  exclude a ha hne := by
    constructor
    · intro b hb he
      rcases degree_pair ha with h | h | h | h <;>
        rcases degree_pair hb with hb | hb | hb | hb <;> omega
    · rintro v hv hle ⟨z, hz⟩
      rcases degree_pair ha with h | h | h | h <;> omega
  force v hv hle hmod := by obtain ⟨z, hz⟩ := hmod; omega
  not_dvd := by decide

end Erdos1160.Order3744
