module

public import Erdos1160.CharacterTraceLists
public import Erdos1160.Order5040DegreeArithmetic

import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-!
# Character arithmetic for order 4320

The order-five column norm, the degree congruence and the mixed degree
moment leave four signed degree profiles. The involution traces for each
profile are incompatible with the class multiplication coefficient.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Order4320

private def degreeChoices : List (ℤ × ℕ) :=
  [(-2, 3), (-2, 8), (-2, 18), (-2, 48), (-1, 4), (-1, 9), (-1, 24), (-1, 54),
    (1, 6), (1, 16), (1, 36), (2, 2), (2, 12), (2, 27), (2, 32)]

private def degreeProfiles : List (List (ℤ × ℕ)) :=
  [[(-1, 4), (-1, 4), (-1, 9), (1, 16)],
    [(-1, 4), (-1, 9), (-1, 24), (1, 36)],
    [(-1, 4), (-1, 9), (1, 6), (1, 6)],
    [(-1, 9), (-1, 24), (1, 16), (1, 16)]]

private theorem degreeChoice_test :
    ∀ (i : Fin 5) (d : Fin 66), ((i.val : ℤ) - 2) ≠ 0 → 2 ≤ d.val →
      d.val ∣ 4320 → (5 : ℤ) ∣ (d.val : ℤ) - ((i.val : ℤ) - 2) →
        ((i.val : ℤ) - 2, d.val) ∈ degreeChoices := by
  decide +kernel

private theorem mem_degreeChoices (w : ℤ) (d : ℕ) (hw : w ≠ 0)
    (habs : w.natAbs ≤ 2) (hd : 2 ≤ d) (hle : d ≤ 65)
    (hdiv : d ∣ 4320) (hcong : (5 : ℤ) ∣ (d : ℤ) - w) :
    (w, d) ∈ degreeChoices := by
  let i : Fin 5 := ⟨(w + 2).toNat, by omega⟩
  let j : Fin 66 := ⟨d, by omega⟩
  have hi : (i.val : ℤ) - 2 = w := by
    dsimp [i]
    omega
  have h := degreeChoice_test i j
  rw [hi] at h
  exact h hw hd hdiv hcong

private def degreeWeight (r : ℤ × ℕ) : ℕ := r.1.natAbs ^ 2

private def passesDegreeTests (l : List (ℤ × ℕ)) : Bool :=
  let mass := 1 + (l.map (fun r => r.2 ^ 2)).sum
  decide ((l.map (fun r => r.1 * (r.2 : ℤ))).sum = -1 ∧ mass ≤ 4320 ∧ mass % 25 = 4320 % 25)

private theorem degreeProfiles_computed :
    ((profilesOfWeight degreeWeight degreeChoices 4).filter passesDegreeTests).all
      (fun l => decide (l ∈ degreeProfiles)) = true := by
  decide +kernel

private theorem exists_degree_profile (R : Multiset (ℤ × ℕ))
    (hrows : ∀ r ∈ R, r.1 ≠ 0 ∧ 2 ≤ r.2 ∧ r.2 ≤ 65 ∧ r.2 ∣ 4320 ∧
      (5 : ℤ) ∣ (r.2 : ℤ) - r.1)
    (hNorm : (R.map fun r => r.1.natAbs ^ 2).sum = 4)
    (hDegreeWeight : (R.map fun r => r.1 * (r.2 : ℤ)).sum = -1)
    (hDegreeMass : 1 + (R.map fun r => r.2 ^ 2).sum ≤ 4320)
    (hCong : (1 + (R.map fun r => r.2 ^ 2).sum) % 25 = 4320 % 25) :
    ∃ l ∈ degreeProfiles, (l : Multiset (ℤ × ℕ)) = R := by
  have hbound : ∀ r ∈ R, r.1.natAbs ≤ 2 := by
    intro r hr
    obtain ⟨S, rfl⟩ := Multiset.exists_cons_of_mem hr
    simp only [Multiset.map_cons, Multiset.sum_cons] at hNorm
    by_contra! h
    have hpow : 9 ≤ r.1.natAbs ^ 2 := Nat.pow_le_pow_left h 2
    omega
  have hvalid : ∀ r ∈ R, r ∈ degreeChoices := by
    rintro ⟨w, d⟩ hr
    obtain ⟨hw, hd, hle, hdiv, hmod⟩ := hrows (w, d) hr
    exact mem_degreeChoices w d hw (hbound (w, d) hr) hd hle hdiv hmod
  have hpos : ∀ r ∈ degreeChoices, 0 < degreeWeight r := by decide +kernel
  obtain ⟨l, hl, hml⟩ := exists_mem_profilesOfWeight degreeWeight degreeChoices R hpos hvalid
  rw [show (R.map degreeWeight).sum = 4 from hNorm] at hl
  refine ⟨l, ?_, hml⟩
  apply of_decide_eq_true
  apply List.all_eq_true.mp degreeProfiles_computed l
  apply List.mem_filter.mpr
  refine ⟨hl, ?_⟩
  simp only [passesDegreeTests, decide_eq_true_eq]
  rw [← hml] at hDegreeWeight hDegreeMass hCong
  exact ⟨hDegreeWeight, hDegreeMass, hCong⟩

private def centralizerSizes : List ℕ := [4, 8, 12, 16, 20, 24, 32, 36, 40, 48, 60]

private theorem mem_centralizerSizes_aux (c : Fin 66) :
    (c : ℕ) ∣ 4320 → 4 ∣ (c : ℕ) → 0 < (c : ℕ) → (c : ℕ) ∈ centralizerSizes := by
  fin_cases c <;> decide +kernel

private theorem mem_centralizerSizes {c : ℕ}
    (hcdiv : c ∣ 4320) (hc4 : 4 ∣ c) (hcpos : 0 < c) (hcle : c ≤ 65) :
    c ∈ centralizerSizes :=
  mem_centralizerSizes_aux ⟨c, by omega⟩ hcdiv hc4 hcpos

private def traceWeight (rows : List CharacterTraceRow) : ℤ :=
  (rows.map fun r => r.1 * r.2.2).sum

private def traceScaledMoment (rows : List CharacterTraceRow) : ℤ :=
  4320 + (rows.map fun r => r.1 * r.2.2 ^ 2 * ((4320 / r.2.1 : ℕ) : ℤ)).sum

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1200000 in
private theorem traceRows_impossible (i : Fin degreeProfiles.length) :
    ∀ c ∈ centralizerSizes, ∀ rows ∈ characterTraceLists (c - 1) degreeProfiles[i],
      traceWeight rows = -1 → traceScaledMoment rows ≠ 5 * (c : ℤ) ^ 2 := by
  fin_cases i <;> decide +kernel

/-- The supported order-five column and involution traces are inconsistent. -/
theorem false_of_supported_rows (c : ℕ) (R : Multiset CharacterTraceRow)
    (hcdiv : c ∣ 4320) (hc4 : 4 ∣ c) (hcpos : 0 < c) (hcle : c ≤ 65)
    (hrows : ∀ r ∈ R, r.1 ≠ 0 ∧ 2 ≤ r.2.1 ∧ r.2.1 ≤ 65 ∧ r.2.1 ∣ 4320 ∧
      (5 : ℤ) ∣ (r.2.1 : ℤ) - r.1 ∧ (4 : ℤ) ∣ r.2.2 - (r.2.1 : ℤ) ∧ r.2.2.natAbs < r.2.1)
    (hNorm : (R.map fun r => r.1.natAbs ^ 2).sum = 4)
    (hDegreeWeight : (R.map fun r => r.1 * (r.2.1 : ℤ)).sum = -1)
    (hDegreeMass : 1 + (R.map fun r => r.2.1 ^ 2).sum ≤ 4320)
    (hCong : (1 + (R.map fun r => r.2.1 ^ 2).sum) % 25 = 4320 % 25)
    (hTraceWeight : (R.map fun r => r.1 * r.2.2).sum = -1)
    (hTraceMass : 1 + (R.map fun r => r.2.2.natAbs ^ 2).sum ≤ c)
    (hScale : (4320 : ℤ) + (R.map fun r => r.1 * r.2.2 ^ 2 * ((4320 / r.2.1 : ℕ) : ℤ)).sum =
      5 * (c : ℤ) ^ 2) : False := by
  have hdegree : ∀ r ∈ R.map characterDegreeRow, r.1 ≠ 0 ∧ 2 ≤ r.2 ∧ r.2 ≤ 65 ∧
      r.2 ∣ 4320 ∧ (5 : ℤ) ∣ (r.2 : ℤ) - r.1 := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hr
    obtain ⟨hw, hmin, hmax, hdvd, hmod, _, _⟩ := hrows s hs
    exact ⟨hw, hmin, hmax, hdvd, hmod⟩
  obtain ⟨l, hl, hR⟩ := exists_degree_profile (R.map characterDegreeRow) hdegree
    (by simpa only [Multiset.map_map, Function.comp_def, characterDegreeRow] using hNorm)
    (by simpa only [Multiset.map_map, Function.comp_def, characterDegreeRow] using hDegreeWeight)
    (by simpa only [Multiset.map_map, Function.comp_def, characterDegreeRow] using hDegreeMass)
    (by simpa only [Multiset.map_map, Function.comp_def, characterDegreeRow] using hCong)
  obtain ⟨rows, hproj, hrowsR⟩ := exists_character_trace_list_of_degree_multiset R l hR.symm
  obtain ⟨i, hi, hli⟩ := List.mem_iff_getElem.mp hl
  have hvalid : ∀ r ∈ rows, r.2.2.natAbs < r.2.1 ∧ (4 : ℤ) ∣ r.2.2 - (r.2.1 : ℤ) := by
    intro r hr
    have hr' : r ∈ R := by rw [← hrowsR]; exact hr
    obtain ⟨_, _, _, _, _, hmod, habs⟩ := hrows r hr'
    exact ⟨habs, hmod⟩
  rw [← hrowsR] at hTraceWeight hTraceMass hScale
  have hmass : characterTraceMass rows ≤ c - 1 := by
    change 1 + characterTraceMass rows ≤ c at hTraceMass
    omega
  have hmem := mem_characterTraceLists (c - 1) rows (by omega) hmass hvalid
  rw [hproj, ← hli] at hmem
  exact traceRows_impossible ⟨i, hi⟩ c (mem_centralizerSizes hcdiv hc4 hcpos hcle) rows hmem
    hTraceWeight hScale

end Erdos1160.Order4320
