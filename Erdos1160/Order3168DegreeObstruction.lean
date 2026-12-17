module

public import Erdos1160.CharacterDegreeEdges
import Mathlib.NumberTheory.Divisors

@[expose] public section

open Finset

namespace Erdos1160.Order3168

private theorem degree_pair {a : ℕ} (ha : IsDegreeEdgeStart 3168 a) :
    a = 2 ∨ a = 3 ∨ a = 8 ∨ a = 11 ∨ a = 32 := by
  obtain ⟨hmin, hdiv, hnext⟩ := ha
  have hmem : a ∈ (3168 : ℕ).divisors.filter (fun x => 2 ≤ x ∧ x + 1 ∣ 3168) :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv, by decide⟩, hmin, hnext⟩
  have hset : (3168 : ℕ).divisors.filter (fun x => 2 ≤ x ∧ x + 1 ∣ 3168) =
      {2, 3, 8, 11, 32} := by decide +kernel
  simpa only [hset, mem_insert, mem_singleton] using hmem

def degreeEdgeObstruction : DegreeEdgeObstruction 3168 11 5 where
  source := 3
  fiber := 4
  exclude a ha hne := by
    constructor
    · intro b hb he
      rcases degree_pair ha with h | h | h | h | h <;>
        rcases degree_pair hb with hb | hb | hb | hb | hb <;> omega
    · rintro v hv hle ⟨z, hz⟩
      rcases degree_pair ha with h | h | h | h | h <;> omega
  force v hv hle hmod := by obtain ⟨z, hz⟩ := hmod; omega
  not_dvd := by decide

end Erdos1160.Order3168
