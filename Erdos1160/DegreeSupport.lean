module

public import Erdos1160.CompleteRows
import all Erdos1160.CharacterRowSearch

/-!
# Testing the support of the character rows

When the centralizer equals its Sylow subgroup, a degree prime to p
must be visible either among the exceptional entries or among the
nonzero common entries.
-/

@[expose] public section

open Finset

namespace Erdos1160.CharacterRows

def degreePairs (A : Finset ℕ) (p t : ℕ) : Finset (ℤ × ℕ) :=
  (coefficientRange t ×ˢ A).filter fun z => z.1 ≠ 0 ∧ (p : ℤ) ∣ (z.2 : ℤ) - z.1

def containsDegree (A : Finset ℕ) (n p t k : ℕ) (B : Finset ℕ) : Bool :=
  decide (∃ s ∈ ({1, -1} : Finset ℤ), ∃ b ∈ coefficientRange t,
    let h := b - s
    let m := (t : ℤ) - 1 - 2 * s * h - k * h ^ 2
    0 ≤ m ∧ ∃ D ∈ A, k * D ^ 2 ≤ n ∧ (p : ℤ) ∣ (D : ℤ) - (h - t * s) ∧
      let w := -1 - (D : ℤ) * (k * h + s)
      let L := degreePairs A p t
      (D ∈ B ∧ rowSearch L t 0 m w = true) ∨
        ∃ z ∈ L, z.2 ∈ B ∧ z.1 ^ 2 ≤ m ∧ rowSearch L t 0 (m - z.1 ^ 2) (w - z.2 * z.1) = true)

variable {α : Type} [Fintype α] [DecidableEq α] {d : α → ℕ} {e : α}
variable {A B : Finset ℕ} {n p t k : ℕ}

omit [Fintype α] [DecidableEq α] in
private theorem commonSearch (v : α → ℤ) (d : α → ℕ) (S : Finset α)
    (hA : ∀ z ∈ S, d z ∈ A) (hr : ∀ z ∈ S, (p : ℤ) ∣ (d z : ℤ) - v z)
    (hm : ∑ z ∈ S, v z ^ 2 ≤ (t : ℤ)) :
    rowSearch (degreePairs A p t) t 0 (∑ z ∈ S, v z ^ 2)
      (∑ z ∈ S, (d z : ℤ) * v z) = true := by
  let T := S.filter fun z => v z ≠ 0
  have hs (f : α → ℤ) (hf : ∀ z, v z = 0 → f z = 0) : ∑ z ∈ T, f z = ∑ z ∈ S, f z :=
    sum_subset (filter_subset _ _) fun z hz h => hf z (by simpa [T, hz] using h)
  rw [← hs (fun z => v z ^ 2) (by intro z hz; simp [hz]),
    ← hs (fun z => (d z : ℤ) * v z) (by intro z hz; simp [hz])]
  refine rowSearch_of_support _ v d T ?_ (fun z hz => (mem_filter.mp hz).2) t 0
    (fun z _ => Nat.zero_le _) ?_
  · intro z hz
    obtain ⟨hz', hv⟩ := mem_filter.mp hz
    have hb := (single_le_sum (fun i _ => sq_nonneg (v i)) hz').trans hm
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_coefficientRange hb, hA z hz'⟩, hv, hr z hz'⟩
  · rwa [hs (fun z => v z ^ 2) (by intro z hz; simp [hz])]

theorem CompleteRows.containsDegree (rows : CompleteRows d e p t)
    (ht : 0 < t) (hk : k * t = p - 1) (hk' : 0 < k)
    (hds : ∑ z, d z ^ 2 = n) (he : d e = 1) (hd : ∀ z, z ≠ e → d z ∈ A)
    (hB : A ⊆ B ∨ ∃ z, z ≠ e ∧ ¬ p ∣ d z ∧ d z ∈ B) :
    containsDegree A n p t k B = true := by
  obtain ⟨v, s, h, D, E, hs, hve, hne, hkt, hE, hn, hw, hr⟩ := rows
  have hcard : E.card = k := Nat.eq_of_mul_eq_mul_right ht (hkt.trans hk.symm)
  let S := univ.erase e \ E
  have hsub : E ⊆ univ.erase e :=
    fun z hz => mem_erase.mpr ⟨fun h => hne (h ▸ hz), mem_univ _⟩
  have hsum (f : α → ℤ) (a : ℤ) (h : ∀ z ∈ E, f z = a) :
      ∑ z ∈ S, f z = (∑ z, f z) - f e - k * a := by
    have hb := sum_sdiff hsub (f := f)
    rw [sum_congr rfl h, sum_const, nsmul_eq_mul, sum_erase_eq_sub (mem_univ e), hcard] at hb
    exact eq_sub_of_add_eq hb
  have hm : ∑ z ∈ S, v z ^ 2 = t - (1 : ℤ) - 2 * s * h - k * h ^ 2 := by
    rw [hsum _ (h ^ 2) (fun z hz => by rw [(hE z hz).2]), hve]
    linarith
  have hw' : ∑ z ∈ S, (d z : ℤ) * v z = -1 - D * (k * h + s) := by
    rw [hsum _ ((D : ℤ) * h) (fun z hz => by rw [(hE z hz).1, (hE z hz).2]), he, hve]
    push_cast
    linarith
  have hpos := sum_nonneg (s := S) fun z _ => sq_nonneg (v z)
  have hbound : (h + s) ^ 2 + (∑ z ∈ S, v z ^ 2) ≤ (t : ℤ) := by
    have hk₀ := mul_nonneg (show (0 : ℤ) ≤ k - (1 : ℤ) by omega) (sq_nonneg h)
    have hs' : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    linarith
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < E.card)
  have hxe : x ≠ e := fun h => hne (h ▸ hx)
  have hD := hd x hxe
  have hres := hr x
  rw [(hE x hx).1] at hD
  rw [(hE x hx).1, (hE x hx).2, ite_eq_left hx] at hres
  have hA (z : α) (hz : z ∈ S) := hd z (mem_erase.mp (mem_sdiff.mp hz).1).1
  have hc (z : α) (hz : z ∈ S) : (p : ℤ) ∣ (d z : ℤ) - v z := by
    simpa only [ite_eq_right (mem_sdiff.mp hz).2, sub_zero] using hr z
  have hnorm : ∑ z ∈ S, v z ^ 2 ≤ (t : ℤ) := by linarith [sq_nonneg (h + s)]
  rw [CharacterRows.containsDegree, decide_eq_true_eq]
  refine ⟨s, by simp [hs], h + s, mem_coefficientRange (by linarith), ?_⟩
  dsimp only
  rw [add_sub_cancel_right, ← hm]
  refine ⟨hpos, D, hD, ?_, hres, ?_⟩
  · have hle := (sum_le_univ_sum_of_nonneg (s := E)
      (fun z => Nat.zero_le (d z ^ 2))).trans_eq hds
    rwa [sum_congr rfl (show ∀ z ∈ E, d z ^ 2 = D ^ 2 from fun z hz => by rw [(hE z hz).1]),
      sum_const, smul_eq_mul, hcard] at hle
  rw [← hw']
  by_cases hb : D ∈ B
  · exact Or.inl ⟨hb, commonSearch v d S hA hc hnorm⟩
  obtain ⟨z, hze, hp, hzB⟩ := hB.resolve_left (fun h => hb (h hD))
  have hz : z ∈ S := mem_sdiff.mpr
    ⟨mem_erase.mpr ⟨hze, mem_univ _⟩, fun h => hb ((hE z h).1 ▸ hzB)⟩
  have hv : v z ≠ 0 := by
    intro h
    have ht' := hc z hz
    rw [h, sub_zero, Int.natCast_dvd_natCast] at ht'
    exact hp ht'
  have hsq := single_le_sum (fun i _ => sq_nonneg (v i)) hz
  refine Or.inr ⟨(v z, d z), mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_coefficientRange (hsq.trans hnorm), hA z hz⟩, hv, hc z hz⟩, hzB, hsq, ?_⟩
  try dsimp only
  rw [← sum_erase_eq_sub hz, ← sum_erase_eq_sub hz]
  exact commonSearch v d (S.erase z) (fun i hi => hA i (mem_of_mem_erase hi))
    (fun i hi => hc i (mem_of_mem_erase hi))
    ((sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun i _ _ => sq_nonneg (v i))).trans hnorm)

end Erdos1160.CharacterRows
