module

public import Erdos1160.Order5040DegreeProfiles

public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.NormNum

/-!
# Degree profiles of the nontrivial characters supported at order seven

The squared column weights give a budget of six. Enumerating multiplicities
within this budget, then testing the weighted degree sum and squared degree
mass, gives the possible profiles.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private def degreeChoices : List (ℤ × ℕ) :=
  [(-2, 5), (-2, 12), (-2, 40), (-1, 6), (-1, 20), (-1, 48),
    (1, 8), (1, 15), (1, 36), (2, 2), (2, 9), (2, 16), (2, 30)]

private theorem degreeChoice_test :
    ∀ (i : Fin 5) (d : Fin 71), ((i.val : ℤ) - 2) ≠ 0 → 2 ≤ d.val →
      d.val ∣ 5040 → (7 : ℤ) ∣ (d.val : ℤ) - ((i.val : ℤ) - 2) →
        ((i.val : ℤ) - 2, d.val) ∈ degreeChoices := by
  decide +kernel

private theorem mem_degreeChoices (w : ℤ) (d : ℕ) (hw : w ≠ 0)
    (habs : w.natAbs ≤ 2) (hd : 2 ≤ d) (hle : d ≤ 70)
    (hdiv : d ∣ 5040) (hcong : (7 : ℤ) ∣ (d : ℤ) - w) :
    (w, d) ∈ degreeChoices := by
  let i : Fin 5 := ⟨(w + 2).toNat, by omega⟩
  let j : Fin 71 := ⟨d, by omega⟩
  have hi : (i.val : ℤ) - 2 = w := by
    dsimp [i]
    omega
  have h := degreeChoice_test i j
  rw [hi] at h
  exact h hw hd hdiv hcong

/-- Lists formed from bounded multiplicities of the given choices. -/
def profilesOfWeight {α : Type} (weight : α → ℕ) :
    List α → ℕ → List (List α)
  | [], budget => if budget = 0 then [[]] else []
  | a :: choices, budget => (List.range (budget + 1)).flatMap fun k =>
      if k * weight a ≤ budget then
        (profilesOfWeight weight choices (budget - k * weight a)).map
          (fun tail => List.replicate k a ++ tail)
      else []

/-- A multiset of allowed choices has a representative in the weighted enumeration. -/
theorem exists_mem_profilesOfWeight {α : Type} [DecidableEq α]
    (weight : α → ℕ) (choices : List α) (m : Multiset α)
    (hpos : ∀ x ∈ choices, 0 < weight x) (hrows : ∀ x ∈ m, x ∈ choices) :
    ∃ l ∈ profilesOfWeight weight choices (m.map weight).sum, (l : Multiset α) = m := by
  induction choices generalizing m with
  | nil =>
    have hm : m = 0 :=
      Multiset.eq_zero_iff_forall_notMem.mpr fun x hx => List.not_mem_nil (hrows x hx)
    subst m
    simp [profilesOfWeight]
  | cons a choices ih =>
    let tail := m.filter (· ≠ a)
    let k := m.count a
    have hparts : Multiset.replicate k a + tail = m := by
      rw [← Multiset.filter_eq']
      exact Multiset.filter_add_not (· = a) m
    have hbudget : k * weight a + (tail.map weight).sum = (m.map weight).sum := by
      simpa [nsmul_eq_mul] using congrArg (fun s : Multiset α => (s.map weight).sum) hparts
    have hkle : k ≤ (m.map weight).sum := by
      have hka := Nat.le_mul_of_pos_right k (hpos a List.mem_cons_self)
      omega
    have hprod : k * weight a ≤ (m.map weight).sum := by omega
    have htail : ∀ x ∈ tail, x ∈ choices := by
      intro x hx
      have h := Multiset.mem_filter.mp hx
      exact (List.mem_cons.mp (hrows x h.1)).resolve_left h.2
    obtain ⟨l, hl, hml⟩ := ih tail (fun x hx => hpos x (List.mem_cons_of_mem _ hx)) htail
    refine ⟨List.replicate k a ++ l, ?_, ?_⟩
    · rw [profilesOfWeight]
      refine List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega), ?_⟩
      rw [ite_eq_left hprod, show (m.map weight).sum - k * weight a = (tail.map weight).sum by omega]
      exact List.mem_map.mpr ⟨l, hl, rfl⟩
    · rw [← Multiset.coe_add, Multiset.coe_replicate, hml, hparts]

private def degreeWeight (r : ℤ × ℕ) : ℕ := r.1.natAbs ^ 2

private def passesDegreeTests (l : List (ℤ × ℕ)) : Bool :=
  let mass := 1 + (l.map (fun r => r.2 ^ 2)).sum
  decide ((l.map (fun r => r.1 * (r.2 : ℤ))).sum = -1 ∧ mass ≤ 5040 ∧ mass % 49 = 5040 % 49)

private theorem degreeProfiles_computed :
    ((profilesOfWeight degreeWeight degreeChoices 6).filter passesDegreeTests).all
      (fun l => decide (l ∈ order5040DegreeProfiles)) = true := by
  decide +kernel

/-- The order-seven column constraints leave exactly the listed degree profiles. -/
theorem order5040_degree_profiles (R : Multiset (ℤ × ℕ))
    (hrows : ∀ r ∈ R, r.1 ≠ 0 ∧ 2 ≤ r.2 ∧ r.2 ≤ 70 ∧ r.2 ∣ 5040 ∧
      (7 : ℤ) ∣ (r.2 : ℤ) - r.1)
    (hNorm : (R.map fun r => r.1.natAbs ^ 2).sum = 6)
    (hDegreeWeight : (R.map fun r => r.1 * (r.2 : ℤ)).sum = -1)
    (hDegreeMass : 1 + (R.map fun r => r.2 ^ 2).sum ≤ 5040)
    (hCong : (1 + (R.map fun r => r.2 ^ 2).sum) % 49 = 5040 % 49) :
    ∃ l ∈ order5040DegreeProfiles, (l : Multiset (ℤ × ℕ)) = R := by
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
  rw [show (R.map degreeWeight).sum = 6 from hNorm] at hl
  refine ⟨l, ?_, hml⟩
  apply of_decide_eq_true
  apply List.all_eq_true.mp degreeProfiles_computed l
  apply List.mem_filter.mpr
  refine ⟨hl, ?_⟩
  simp only [passesDegreeTests, decide_eq_true_eq]
  rw [← hml] at hDegreeWeight hDegreeMass hCong
  exact ⟨hDegreeWeight, hDegreeMass, hCong⟩

end Erdos1160
