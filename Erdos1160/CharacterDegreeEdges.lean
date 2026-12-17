module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Degree constraints for inverse pairs in prime-order cyclic restrictions
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- An integral vector of squared norm two and degree-weighted sum minus
one is the difference of unit vectors at consecutive degrees. -/
theorem exists_character_degree_edge {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℕ) (hd : ∀ x, 2 ≤ d x) (u : α → ℤ)
    (hnorm : ∑ x, u x ^ 2 = 2) (hweight : ∑ x, (d x : ℤ) * u x = -1) :
    ∃ a b, d b = d a + 1 ∧
      ∀ x, u x = (if a = x then 1 else 0) - (if b = x then 1 else 0) := by
  classical
  have hval (x : α) : u x = -1 ∨ u x = 0 ∨ u x = 1 := by
    have hx : u x ^ 2 ≤ 2 := (single_le_sum (fun i _ => sq_nonneg (u i)) (mem_univ x)).trans_eq hnorm
    have hlo : -1 ≤ u x := by
      by_contra! h
      have : u x ≤ -2 := by omega
      nlinarith [sq_nonneg (u x + 2)]
    have hhi : u x ≤ 1 := by
      by_contra! h
      have : 2 ≤ u x := by omega
      nlinarith [sq_nonneg (u x - 2)]
    omega
  let S := univ.filter fun x => u x ≠ 0
  have hcard : S.card = 2 := by
    have h : (S.card : ℤ) = 2 := calc
      _ = ∑ x, (if u x ≠ 0 then (1 : ℤ) else 0) := by rw [← Finset.sum_filter]; simp [S]
      _ = ∑ x, u x ^ 2 := by
        refine sum_congr rfl fun x _ => ?_
        rcases hval x with hx | hx | hx <;> simp [hx]
      _ = 2 := hnorm
    exact_mod_cast h
  obtain ⟨a, b, hab, hS⟩ := card_eq_two.mp hcard
  have hmem (x : α) : u x ≠ 0 ↔ x = a ∨ x = b := by
    have h : x ∈ S ↔ x = a ∨ x = b := by rw [hS]; simp
    simpa [S] using h
  have habsum : (d a : ℤ) * u a + (d b : ℤ) * u b = -1 := by
    have h := sum_subset (s₁ := S) (s₂ := univ) (f := fun x => (d x : ℤ) * u x)
      (subset_univ S) (fun x _ hx => by
        have hu : u x = 0 := by simpa [S] using hx
        simp [hu])
    rw [hS, sum_pair hab] at h
    exact h.trans hweight
  have ha := hval a
  have hb := hval b
  have ha0 := (hmem a).mpr (Or.inl rfl)
  have hb0 := (hmem b).mpr (Or.inr rfl)
  have hda := hd a
  have hdb := hd b
  have hpair : (u a = 1 ∧ u b = -1 ∧ d b = d a + 1) ∨
      (u b = 1 ∧ u a = -1 ∧ d a = d b + 1) := by
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
      simp [ha, hb] at habsum ⊢ <;> omega
  rcases hpair with ⟨ha, hb, he⟩ | ⟨hb, ha, he⟩
  · refine ⟨a, b, he, fun x => ?_⟩
    by_cases hxa : x = a
    · subst x; simp [ha, hab.symm]
    by_cases hxb : x = b
    · subst x; simp [hb, hab]
    have hx : u x = 0 := by simpa [hxa, hxb] using not_congr (hmem x)
    simp [hx, Ne.symm hxa, Ne.symm hxb]
  · refine ⟨b, a, he, fun x => ?_⟩
    by_cases hxa : x = a
    · subst x; simp [ha, hab.symm]
    by_cases hxb : x = b
    · subst x; simp [hb, hab]
    have hx : u x = 0 := by simpa [hxa, hxb] using not_congr (hmem x)
    simp [hx, Ne.symm hxa, Ne.symm hxb]

/-- A divisor and its successor can be the degrees at the two ends of an edge. -/
def IsDegreeEdgeStart (n a : ℕ) : Prop := 2 ≤ a ∧ a ∣ n ∧ a + 1 ∣ n

/-- Every occurring edge starts at one degree, where the number of outgoing edges
per character has a common value that cannot divide the total number of edges. -/
structure DegreeEdgeObstruction (n p k : ℕ) where
  source : ℕ
  fiber : ℕ
  exclude : ∀ a, IsDegreeEdgeStart n a → a ≠ source →
    (∀ b, IsDegreeEdgeStart n b → b + 1 ≠ a) ∧
    (∀ v : ℕ, 0 < v → v ≤ k → ¬ (p : ℤ) ∣ (a : ℤ) + 2 * v)
  force : ∀ v : ℕ, 0 < v → v ≤ k → (p : ℤ) ∣ (source : ℤ) + 2 * v → v = fiber
  not_dvd : ¬ fiber ∣ k

theorem DegreeEdgeObstruction.false_of_edges {n p k : ℕ} (c : DegreeEdgeObstruction n p k)
    {α : Type*} [Fintype α] [DecidableEq α] (d : α → ℕ) (hmin : ∀ x, 2 ≤ d x)
    (hd : ∀ x, d x ∣ n) (a b : Fin k → α) (hstep : ∀ i, d (b i) = d (a i) + 1)
    (hcong : ∀ x, (p : ℤ) ∣ (d x : ℤ) + 2 * ∑ i : Fin k,
      ((if a i = x then (1 : ℤ) else 0) - (if b i = x then (1 : ℤ) else 0))) : False := by
  classical
  let outdeg (x : α) := (univ.filter (fun i : Fin k => a i = x)).card
  have hle (x : α) : outdeg x ≤ k := by
    simpa [outdeg] using (card_le_card (filter_subset (fun i : Fin k => a i = x) univ))
  have hpos (i : Fin k) : 0 < outdeg (a i) :=
    Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hpairs (i : Fin k) : IsDegreeEdgeStart n (d (a i)) :=
    ⟨hmin _, hd _, by rw [← hstep i]; exact hd (b i)⟩
  have hnoin (x : α) (hx : ∀ i, b i ≠ x) : (p : ℤ) ∣ (d x : ℤ) + 2 * (outdeg x : ℤ) := by
    simpa [hx, outdeg] using hcong x
  have hsource (i : Fin k) : d (a i) = c.source := by
    by_contra hh
    obtain ⟨hno, hmod⟩ := c.exclude _ (hpairs i) hh
    apply hmod _ (hpos i) (hle _)
    apply hnoin
    intro j hj
    exact hno _ (hpairs j) ((hstep j).symm.trans (congrArg d hj))
  have hfiber (i : Fin k) : outdeg (a i) = c.fiber := by
    have hmod := hnoin (a i) (fun j hj => by
      have he := hstep j; rw [hj, hsource i, hsource j] at he; omega)
    rw [hsource i] at hmod
    exact c.force _ (hpos i) (hle _) hmod
  have htotal : k = (univ.image a).card * c.fiber := calc
    k = (univ : Finset (Fin k)).card := by simp
    _ = ∑ x ∈ univ.image a, outdeg x := card_eq_sum_card_image a univ
    _ = ∑ _ ∈ univ.image a, c.fiber := by
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact hfiber i
    _ = _ := by simp
  exact c.not_dvd ⟨(univ.image a).card, htotal.trans (Nat.mul_comm ..)⟩

theorem DegreeEdgeObstruction.false_of_differences {n p k : ℕ} (c : DegreeEdgeObstruction n p k)
    {α : Type*} [Fintype α] [DecidableEq α] (d : α → ℕ)
    (hmin : ∀ x, 2 ≤ d x) (hd : ∀ x, d x ∣ n) (u : Fin k → α → ℤ)
    (hnorm : ∀ i, ∑ x, u i x ^ 2 = 2) (hweight : ∀ i, ∑ x, (d x : ℤ) * u i x = -1)
    (hcong : ∀ x, (p : ℤ) ∣ (d x : ℤ) + 2 * ∑ i, u i x) : False := by
  classical
  choose a b hstep huv using fun i => exists_character_degree_edge d hmin (u i) (hnorm i) (hweight i)
  apply c.false_of_edges d hmin hd a b hstep
  intro x
  simpa only [huv] using hcong x

end Erdos1160
