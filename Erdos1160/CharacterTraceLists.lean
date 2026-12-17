module

public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Data.Multiset.MapFold
public import Mathlib.Data.Int.Basic

@[expose] public section

namespace Erdos1160

/-- The signed prime-class weight, degree and involution trace of one character. -/
abbrev CharacterTraceRow := ℤ × ℕ × ℤ

/-- The signed weight and degree, with the involution trace omitted. -/
def characterDegreeRow (r : CharacterTraceRow) : ℤ × ℕ :=
  (r.1, r.2.1)

/-- The squared trace mass of a list of character rows. -/
def characterTraceMass (rows : List CharacterTraceRow) : ℕ :=
  (rows.map fun r => r.2.2.natAbs ^ 2).sum

/-- Enumerate the traces with their prescribed degrees, congruences and total budget. -/
def characterTraceLists (budget : ℕ) : List (ℤ × ℕ) → List (List CharacterTraceRow)
  | [] => [[]]
  | p :: ps => ((List.range 17).map fun n : ℕ => (n : ℤ) - 8).flatMap fun a =>
      if a.natAbs < p.2 ∧ (4 : ℤ) ∣ a - (p.2 : ℤ) ∧ a.natAbs ^ 2 ≤ budget then
        (characterTraceLists (budget - a.natAbs ^ 2) ps).map fun rows => (p.1, p.2, a) :: rows
      else []

/-- Every compatible trace list of squared mass at most eighty occurs in the enumeration. -/
theorem mem_characterTraceLists (budget : ℕ) (rows : List CharacterTraceRow)
    (hbudget : budget ≤ 80) (hmass : characterTraceMass rows ≤ budget)
    (hrows : ∀ r ∈ rows, r.2.2.natAbs < r.2.1 ∧ (4 : ℤ) ∣ r.2.2 - (r.2.1 : ℤ)) :
    rows ∈ characterTraceLists budget (rows.map characterDegreeRow) := by
  induction rows generalizing budget with
  | nil => simp [characterTraceLists]
  | cons r rows ih =>
    let a := r.2.2
    change a.natAbs ^ 2 + characterTraceMass rows ≤ budget at hmass
    have hab : a.natAbs ^ 2 ≤ budget := by omega
    have ha8 : a.natAbs ≤ 8 := by
      by_contra! h
      have h9 : 9 ≤ a.natAbs := by omega
      have hp : 81 ≤ a.natAbs ^ 2 := Nat.pow_le_pow_left h9 2
      omega
    change r :: rows ∈ characterTraceLists budget (characterDegreeRow r :: rows.map characterDegreeRow)
    rw [characterTraceLists]
    refine List.mem_flatMap.mpr ⟨a, ?_, ?_⟩
    · have hnn : 0 ≤ a + 8 := by dsimp [a] at ha8 ⊢; omega
      have hlt : (a + 8).toNat < 17 := by dsimp [a] at ha8 ⊢; omega
      have hm : ((a + 8).toNat : ℤ) - 8 ∈
          (List.range 17).map (fun n : ℕ => (n : ℤ) - 8) :=
        List.mem_map_of_mem (f := fun n : ℕ => (n : ℤ) - 8) (List.mem_range.mpr hlt)
      simpa only [Int.toNat_of_nonneg hnn, Int.add_sub_cancel] using hm
    · have hr := hrows r (by simp)
      rw [ite_eq_left (by exact ⟨hr.1, hr.2, hab⟩)]
      exact List.mem_map.mpr ⟨rows,
        ih _ (by omega) (by omega) fun s hs => hrows s (by simp [hs]), by simp [characterDegreeRow, a]⟩

/-- Order a multiset of character rows to match a prescribed degree list. -/
theorem exists_character_trace_list_of_degree_multiset (R : Multiset CharacterTraceRow)
    (degrees : List (ℤ × ℕ)) (h : R.map characterDegreeRow = (degrees : Multiset (ℤ × ℕ))) :
    ∃ rows : List CharacterTraceRow, rows.map characterDegreeRow = degrees ∧
      (rows : Multiset CharacterTraceRow) = R := by
  induction degrees generalizing R with
  | nil =>
    have hR : R = 0 := by
      apply Multiset.card_eq_zero.mp
      simpa using congrArg Multiset.card h
    exact ⟨[], rfl, hR.symm⟩
  | cons d degrees ih =>
    obtain ⟨r, hr, hdr, htail⟩ := (Multiset.map_eq_cons characterDegreeRow R degrees d).mpr h
    obtain ⟨rows, hd, hR⟩ := ih (R.erase r) htail
    exact ⟨r :: rows, by simp [hdr, hd], by
      change r ::ₘ (rows : Multiset CharacterTraceRow) = R
      rw [hR, Multiset.cons_erase hr]⟩

end Erdos1160
