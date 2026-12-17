module

public import Erdos1160.CharacterRowSearch

/-!
# Reduction to a finite search of integer rows

For a single row, keep all the nonprincipal entries. For several rows,
separate the exceptional entries, whose degrees coincide, and search the
common entries with the resulting norm and degree sum.
-/

@[expose] public section

open Finset

namespace Erdos1160.CharacterRows

/-- The equations after separating the exceptional entries. -/
def exceptionalSearch (n p t c k q bad : ℕ) : Bool :=
  decide (∃ s ∈ ({1, -1} : Finset ℤ), ∃ b ∈ coefficientRange t,
    let h := b - s
    let m := (t : ℤ) - 1 - 2 * s * h - k * h ^ 2
    0 ≤ m ∧ ∃ D ∈ degreeTable n, k * D ^ 2 ≤ n ∧ (k ≤ q - 1 ∨ q ∣ D) ∧
      DegreeResidue p c bad D (h - t * s) ∧
      rowSearch (commonPairs n p t c bad) t 0 m (-1 - D * (k * h + s)) = true)

/-- The single row and multiple row tests, selected by the number of orbits. -/
def characterSearch (n p t c q bad : ℕ) : Bool :=
  let k := (p - 1) / t
  if k = 1 then rowSearch (commonPairs n p t c bad) t 0 t (-1)
  else exceptionalSearch n p t c k q bad

variable {α : Type*} [Fintype α] [DecidableEq α] {n p t c bad : ℕ}

private theorem single_row_search (d : α → ℕ) (e x : α) (hx : x ≠ e) (he : d e = 1)
    (hd : ∀ z, z ≠ e → d z ∈ degreeTable n)
    (v : α → ℤ) (s : ℤ) (hs : s = 1 ∨ s = -1) (hve : v e = 1)
    (hn : (∑ z, v z ^ 2) + 2 * s * v x = t)
    (hw : (∑ z, (d z : ℤ) * v z) + (d x : ℤ) * s = 0)
    (hr : ∀ z, z ≠ e → DegreeResidue p c bad (d z) (v z - if z ∈ ({x} : Finset α)
      then t * s else 0)) (hp : p = t + 1) :
    rowSearch (commonPairs n p t c bad) t 0 t (-1) = true := by
  let w (z : α) := v z + if x = z then s else 0
  let S := univ.erase e
  have hm : ∑ z ∈ S, w z ^ 2 = (t : ℤ) := by
    have hsq (z : α) : w z ^ 2 = v z ^ 2 + if x = z then 2 * s * v z + 1 else 0 := by
      unfold w
      split
      · rcases hs with rfl | rfl <;> ring
      · ring
    simp only [hsq, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ite_eq_right hx, S,
      sum_erase_eq_sub (mem_univ e), hve]
    linarith
  have ht : ∑ z ∈ S, (d z : ℤ) * w z = -1 := by
    simp only [w, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq,
      mem_univ, ite_true, ite_eq_right hx, S, sum_erase_eq_sub (mem_univ e), he, hve]
    push_cast
    linarith
  rw [← hm, ← ht]
  refine rowSearch_of_sums w d S (fun z hz => hd z (mem_erase.mp hz).1) ?_ hm.le
  intro z hz
  have hh := hr z (mem_erase.mp hz).1
  by_cases heq : z = x
  · subst z
    simp only [mem_singleton, ite_true] at hh
    simp only [w, ite_true, DegreeResidue]
    have hdiv : (p : ℤ) ∣ v x + s - (v x - t * s) := by
      refine ⟨s, ?_⟩
      rw [hp]
      push_cast
      ring
    rcases hh with h | ⟨h, hl⟩
    · exact Or.inl (by simpa [add_comm] using dvd_add hdiv h)
    · exact Or.inr ⟨by convert dvd_sub h hdiv using 1; ring, hl⟩
  · simpa only [w, mem_singleton, ite_eq_right heq, ite_eq_right (Ne.symm heq),
      add_zero, sub_zero] using hh

private theorem multiple_row_search (d : α → ℕ) (e : α) (he : d e = 1)
    (hd : ∀ z, z ≠ e → d z ∈ degreeTable n) (hds : ∑ z, d z ^ 2 = n)
    (v : α → ℤ) (s h : ℤ) (D q : ℕ) (E : Finset α)
    (hs : s = 1 ∨ s = -1) (hve : v e = 1) (hne : e ∉ E) (hk : 1 ≤ E.card)
    (hD' : E.card ≤ q - 1 ∨ q ∣ D) (hE : ∀ z ∈ E, d z = D ∧ v z = h)
    (hn : (∑ z, v z ^ 2) + 2 * s * h = t)
    (hw : (∑ z, (d z : ℤ) * v z) + (D : ℤ) * s = 0)
    (hr : ∀ z, z ≠ e → DegreeResidue p c bad (d z) (v z - if z ∈ E then t * s else 0)) :
    exceptionalSearch n p t c E.card q bad = true := by
  let S := univ.erase e \ E
  have hsub : E ⊆ univ.erase e :=
    fun z hz => mem_erase.mpr ⟨fun h => hne (h ▸ hz), mem_univ _⟩
  have hsum (f : α → ℤ) (a : ℤ) (h : ∀ z ∈ E, f z = a) :
      ∑ z ∈ S, f z = (∑ z, f z) - f e - E.card * a := by
    have hb := sum_sdiff hsub (f := f)
    rw [sum_congr rfl h, sum_const, nsmul_eq_mul, sum_erase_eq_sub (mem_univ e)] at hb
    exact eq_sub_of_add_eq hb
  have hm : ∑ z ∈ S, v z ^ 2 = t - (1 : ℤ) - 2 * s * h - E.card * h ^ 2 := by
    rw [hsum _ (h ^ 2) (fun z hz => by rw [(hE z hz).2]), hve]
    linarith
  have ht : ∑ z ∈ S, (d z : ℤ) * v z = -1 - D * (E.card * h + s) := by
    rw [hsum _ ((D : ℤ) * h) (fun z hz => by rw [(hE z hz).1, (hE z hz).2]), he, hve]
    push_cast
    linarith
  have hpos := sum_nonneg (s := S) fun z _ => sq_nonneg (v z)
  have hbound : (h + s) ^ 2 + (∑ z ∈ S, v z ^ 2) ≤ (t : ℤ) := by
    have hk' := mul_nonneg (show (0 : ℤ) ≤ E.card - (1 : ℤ) by omega) (sq_nonneg h)
    have hs' : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    linarith
  obtain ⟨x, hx⟩ := card_pos.mp hk
  have hxe : x ≠ e := fun h => hne (h ▸ hx)
  have hD := hd x hxe
  have hres := hr x hxe
  rw [(hE x hx).1] at hD
  rw [(hE x hx).1, (hE x hx).2, ite_eq_left hx] at hres
  rw [exceptionalSearch, decide_eq_true_eq]
  refine ⟨s, by simp [hs], h + s, mem_coefficientRange (by linarith), ?_⟩
  dsimp only
  rw [add_sub_cancel_right, ← hm]
  refine ⟨hpos, D, hD, ?_, hD', hres, ?_⟩
  · have hle := (sum_le_univ_sum_of_nonneg (s := E)
      (fun z => Nat.zero_le (d z ^ 2))).trans_eq hds
    rwa [sum_congr rfl (show ∀ z ∈ E, d z ^ 2 = D ^ 2 from fun z hz => by rw [(hE z hz).1]),
      sum_const, smul_eq_mul] at hle
  · rw [← ht]
    refine rowSearch_of_sums v d S ?_ ?_ (by linarith [sq_nonneg (h + s)])
    · exact fun z hz => hd z (mem_erase.mp (mem_sdiff.mp hz).1).1
    · intro z hz
      obtain ⟨hz, hz'⟩ := mem_sdiff.mp hz
      simpa only [ite_eq_right hz', sub_zero] using hr z (mem_erase.mp hz).1

/-- The character equations force the finite search to succeed. -/
theorem characterSearch_of_rows (hp : p.Prime) (ht : 1 < t)
    (d : α → ℕ) (e : α) (he : d e = 1)
    (hd : ∀ z, z ≠ e → d z ∈ degreeTable n) (hds : ∑ z, d z ^ 2 = n)
    (v : α → ℤ) (s h : ℤ) (D q : ℕ) (E : Finset α)
    (hs : s = 1 ∨ s = -1) (hve : v e = 1) (hne : e ∉ E) (hk : E.card * t = p - 1)
    (hD' : E.card ≤ q - 1 ∨ q ∣ D) (hE : ∀ z ∈ E, d z = D ∧ v z = h)
    (hn : (∑ z, v z ^ 2) + 2 * s * h = t)
    (hw : (∑ z, (d z : ℤ) * v z) + (D : ℤ) * s = 0)
    (hr : ∀ z, z ≠ e → DegreeResidue p c bad (d z) (v z - if z ∈ E then t * s else 0)) :
    characterSearch n p t c q bad = true := by
  have hpos : 1 ≤ E.card := by
    by_contra! h
    rw [show E.card = 0 by omega, zero_mul] at hk
    have := hp.one_lt
    omega
  have hk' : (p - 1) / t = E.card := by rw [← hk, Nat.mul_div_cancel _ (by omega)]
  simp only [characterSearch, hk']
  split
  · next heq =>
    obtain ⟨x, rfl⟩ := card_eq_one.mp heq
    have hx : x ≠ e := fun h => hne (mem_singleton.mpr h.symm)
    obtain ⟨rfl, rfl⟩ := hE x (mem_singleton_self _)
    rw [heq, one_mul] at hk
    exact single_row_search d e x hx he hd v s hs hve hn hw hr (by omega)
  · exact multiple_row_search d e he hd hds v s h D q E hs hve hne hpos hD' hE hn hw hr

end Erdos1160.CharacterRows
