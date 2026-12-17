module

public import Erdos1160.CommonMoments

/-!
# Applying the involution moment search to several exceptional degrees
-/

@[expose] public section

open Finset

namespace Erdos1160.CharacterRows

def multipleMoments (n p t k : ℕ) (keep : ℕ → Bool := fun _ => true)
    (A : Finset ℕ := degreeTable n) : Bool :=
  decide (∃ s ∈ ({1, -1} : Finset ℤ), ∃ b ∈ coefficientRange t,
    let h := b - s
    let m := (t : ℤ) - 1 - 2 * s * h - k * h ^ 2
    0 ≤ m ∧ ∃ D ∈ A, k * D ^ 2 ≤ n ∧ (p : ℤ) ∣ (D : ℤ) - (h - t * s) ∧
      degreeSearch n p t keep (degreePairs A p t) t 0 m (-1 - D * (k * h + s))
        [(D, k * h + s, k)] = true)

theorem MomentRows.multiple {α : Type} [Fintype α] [DecidableEq α] {d : α → ℕ} {e : α}
    {n p t k : ℕ} {keep : ℕ → Bool} (rows : MomentRows d e n p t keep)
    (ht : 0 < t) (hk : k * t = p - 1) (hk' : 0 < k)
    (hds : ∑ z, d z ^ 2 = n) (he : d e = 1) {A : Finset ℕ} (hd : ∀ z, z ≠ e → d z ∈ A) :
    multipleMoments n p t k keep A = true := by
  obtain ⟨u, hu, hpu, hu₂, hkeep, j, hj, htj, f, hfe, hfs, hf, v, s, h,
    D, E, V, hs, hve, hne, hkt, hE, hn, hw,
    ht₁, ht₂, hr⟩ := rows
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
    rw [hsum _ (h ^ 2) (fun z hz => by rw [(hE z hz).2.1]), hve]
    linarith
  have hw' : ∑ z ∈ S, (d z : ℤ) * v z = -1 - D * (k * h + s) := by
    rw [hsum _ ((D : ℤ) * h) (fun z hz => by rw [(hE z hz).1, (hE z hz).2.1]), he, hve]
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
  rw [(hE x hx).1, (hE x hx).2.1, ite_eq_left hx] at hres
  have hA (z : α) (hz : z ∈ S) := hd z (mem_erase.mp (mem_sdiff.mp hz).1).1
  have hc (z : α) (hz : z ∈ S) : (p : ℤ) ∣ (d z : ℤ) - v z := by
    simpa only [ite_eq_right (mem_sdiff.mp hz).2, sub_zero] using hr z
  have hnorm : ∑ z ∈ S, v z ^ 2 ≤ (t : ℤ) := by linarith [sq_nonneg (h + s)]
  have hfE (z : α) (hz : z ∈ E) := (hE z hz).2.2
  have hB : ∑ z ∈ S, f z ^ 2 = ((n / u : ℕ) : ℤ) - 1 - k * V ^ 2 := by
    rw [hsum _ (V ^ 2) (fun z hz => by rw [hfE z hz]), hfs, hfe, one_pow]
  have hL : ∑ z ∈ S, f z * v z = -1 - V * (k * h + s) := by
    rw [hsum _ (V * h) (fun z hz => by rw [hfE z hz, (hE z hz).2.1]), hfe, hve]
    linarith
  have hZ : ∑ z ∈ S, momentWeight n (d z) (f z) * v z =
      ((j * (n / u) ^ 2 : ℕ) : ℤ) - n - momentWeight n D V * (k * h + s) := by
    have h₁ : momentWeight n 1 1 = (n : ℤ) := by simp [momentWeight]
    rw [hsum _ (momentWeight n D V * h)
      (fun z hz => by rw [(hE z hz).1, hfE z hz, (hE z hz).2.1]), he, hfe, hve, h₁]
    linarith
  rw [multipleMoments, decide_eq_true_eq]
  refine ⟨s, by simp [hs], h + s, mem_coefficientRange (by linarith), ?_⟩
  dsimp only
  rw [add_sub_cancel_right, ← hm]
  refine ⟨hpos, D, hD, ?_, hres, ?_⟩
  · have hle := (sum_le_univ_sum_of_nonneg (s := E)
      (fun z => Nat.zero_le (d z ^ 2))).trans_eq hds
    rwa [sum_congr rfl (show ∀ z ∈ E, d z ^ 2 = D ^ 2 from fun z hz => by rw [(hE z hz).1]),
      sum_const, smul_eq_mul, hcard] at hle
  rw [← hw']
  refine degreeSearch_of_sums v d f hu hpu hu₂ hkeep hj htj S hA hc
    (fun z hz => hf z (mem_erase.mp (mem_sdiff.mp hz).1).1) hnorm ?_ ?_
  · rw [hB]
    exact sub_le_self _ (by positivity)
  intro B hB'
  rw [hB] at hB'
  rw [hL, hZ, sub_sub_cancel, sub_sub_cancel]
  have hx' := hf x hxe
  rw [(hE x hx).1, hfE x hx] at hx'
  apply traceSearch_cons hx' (by omega)
  rw [traceSearch, decide_eq_true_eq]
  exact ⟨by omega, sub_self _, sub_self _⟩

end Erdos1160.CharacterRows
