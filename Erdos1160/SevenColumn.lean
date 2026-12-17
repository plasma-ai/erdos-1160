module

public import Erdos1160.SmallDegreeExclusions

/-!
# Involution columns with exceptional degree sixteen or thirty-two

For two or three automorphisms of a Sylow subgroup of order seven,
a degree congruent to neither zero nor a unit of absolute value one
must be exceptional if its coefficient is nonzero modulo seven.
In particular its trace bound occurs three times or twice in the
column norm.
-/

@[expose] public section

open Finset

namespace Erdos1160.CharacterRows

variable {α : Type} [Fintype α] [DecidableEq α]

private theorem exceptional_entry (v : α → ℤ) (e : α) (E : Finset α) (s h : ℤ)
    {t : ℕ} (ht : t ≤ 3) (hs : s = 1 ∨ s = -1) (hve : v e = 1)
    (he : e ∉ E) (hcard : 0 < E.card) (hE : ∀ i ∈ E, v i = h)
    (hn : (∑ i, v i ^ 2) + 2 * s * h = t)
    (x : α) (hx : x ≠ e) {d : ℕ} (hd : d = 16 ∨ d = 32)
    (hr : (7 : ℤ) ∣ (d : ℤ) - (v x - if x ∈ E then t * s else 0)) : x ∈ E := by
  by_contra hne
  obtain ⟨a, ha⟩ := card_pos.mp hcard
  have he' : e ∉ ({x, a} : Finset α) := by
    simp only [mem_insert, mem_singleton]
    exact not_or.mpr ⟨Ne.symm hx, fun heq => he (heq.symm ▸ ha)⟩
  have hxa : x ∉ ({a} : Finset α) := fun h' => hne ((mem_singleton.mp h').symm ▸ ha)
  have hb := sum_le_univ_sum_of_nonneg (s := {e, x, a}) (fun z => sq_nonneg (v z))
  rw [sum_insert he', sum_insert hxa, sum_singleton, hve, hE _ ha] at hb
  rw [ite_eq_right hne, sub_zero] at hr
  have hsq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> decide
  have hv : v x ^ 2 ≤ 3 := by nlinarith [sq_nonneg (s + h)]
  have hsmall : -1 ≤ v x ∧ v x ≤ 1 := by
    constructor
    · by_contra! h'
      nlinarith [show v x ≤ -2 by omega]
    · by_contra! h'
      nlinarith [show 2 ≤ v x by omega]
  omega

private theorem bound_at_fifteen {u : ℕ} {a : ℤ} (h : TraceAtInvolution 7 u 15 a) :
    a = -13 ∧ 15 ∣ u := by
  obtain ⟨_, _, _, _, hd⟩ := h
  have he : a = -13 := by omega
  subst a
  omega

private theorem sixteen_column {u : ℕ} (hu : 0 < u) (f : α → ℤ)
    (hbound : (u : ℤ) * (∑ z, f z ^ 2) ≤ 30240)
    (E : Finset α) (hk : E.card = 3) (x : α) (hx : x ∉ E)
    (h15 : TraceAtInvolution 7 u 15 (f x)) (h16 : ∀ z ∈ E, TraceAtInvolution 7 u 16 (f z)) :
    False := by
  obtain ⟨hfx, hd⟩ := bound_at_fifteen h15
  have hfe (z : α) (hz : z ∈ E) : f z = -12 := by
    obtain ⟨_, _, _, _, _⟩ := h16 z hz
    omega
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < E.card by omega)
  have hd' := (h16 z hz).2.2.2.2
  rw [hfe z hz] at hd'
  have hu' : 60 ≤ (u : ℤ) := by omega
  have hsum := sum_le_univ_sum_of_nonneg (s := insert x E) (fun z => sq_nonneg (f z))
  rw [sum_insert hx, hfx, sum_congr rfl (show ∀ z ∈ E, f z ^ 2 = (144 : ℤ) from
    fun z hz => by rw [hfe z hz]; decide), sum_const, hk] at hsum
  norm_num at hsum
  nlinarith only [hbound, mul_le_mul hu' hsum (by decide) (by omega)]

private theorem thirty_two_column {u : ℕ} (hu : 0 < u) (f : α → ℤ)
    (hbound : (u : ℤ) * (∑ z, f z ^ 2) ≤ 30240)
    (E : Finset α) (hk : E.card = 2) (x y : α) (hx : x ∉ E) (hy : y ∉ E) (hxy : x ≠ y)
    (h15 : TraceAtInvolution 7 u 15 (f x)) (h48 : TraceAtInvolution 7 u 48 (f y))
    (h32 : ∀ z ∈ E, TraceAtInvolution 7 u 32 (f z)) : False := by
  obtain ⟨hfx, hd⟩ := bound_at_fifteen h15
  have hfe (z : α) (hz : z ∈ E) : f z = 4 ∧ 120 ≤ (u : ℤ) := by
    obtain ⟨_, _, _, _, hdiv⟩ := h32 z hz
    have he : f z = 4 ∨ f z = -24 := by omega
    rcases he with he | he
    · rw [he] at hdiv
      omega
    have hle := (mul_le_mul_of_nonneg_left
      (single_le_sum (fun i _ => sq_nonneg (f i)) (mem_univ z)) (Int.natCast_nonneg u)).trans hbound
    rw [he] at hdiv hle
    norm_num at hle
    omega
  have hfy : 64 ≤ f y ^ 2 := by
    obtain ⟨_, _, _, _, _⟩ := h48
    have he : f y = 20 ∨ f y = -8 ∨ f y = -36 := by omega
    rcases he with he | he | he <;> rw [he] <;> decide
  obtain ⟨z, hz⟩ := card_pos.mp (show 0 < E.card by omega)
  have hsum := sum_le_univ_sum_of_nonneg (s := insert x (insert y E)) (fun z => sq_nonneg (f z))
  rw [sum_insert (by simp [hxy, hx]), sum_insert hy, hfx, sum_congr rfl
    (show ∀ i ∈ E, f i ^ 2 = (16 : ℤ) from fun i hi => by rw [(hfe i hi).1]; decide),
    sum_const, hk] at hsum
  norm_num at hsum
  have hle : 265 ≤ ∑ i, f i ^ 2 := by omega
  nlinarith only [hbound, mul_le_mul (hfe z hz).2 hle (by decide) (by omega)]

end Erdos1160.CharacterRows
