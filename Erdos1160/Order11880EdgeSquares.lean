module

public import Erdos1160.PairedPrimeTerminalObstruction
import Erdos1160.SeedThirteenPrimeSocleDivisors
import Mathlib.Data.Nat.Sqrt

@[expose] public section

open Finset Erdos1160.PairedPrime Erdos1160.SeedThirteen

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem edge_square_test :
    ∀ d ∈ socleFactoredDivisors 11880, 2 ≤ d → d + 1 ∣ 11880 →
    ∀ c ∈ socleFactoredDivisors 11880,
      let q := 11 * d * (d + 1) * c ^ 2
      q = 11880 * (q / 11880).sqrt ^ 2 → d = 5 := by
  decide +kernel

/-- Five paired columns cannot all have the degree-five initial endpoint forced by
the class-square identity. -/
theorem false_of_order11880_edge_squares {α : Type*} (g : DegreeGraph 11880 11 5 α)
    (c : ℕ) (hc : c ∣ 11880)
    (he : ∀ i, ∃ A : ℤ, (11 : ℤ) * g.degree (g.left i) *
      (g.degree (g.left i) + 1 : ℕ) * (c : ℤ) ^ 2 =
      11880 * ((g.degree (g.left i) : ℤ) - A) ^ 2) : False := by
  classical
  have hm {a : ℕ} (h : a ∣ 11880) : a ∈ socleFactoredDivisors 11880 :=
    socleFactoredDivisors_eq _ ▸ Nat.mem_divisors.mpr ⟨h, by decide⟩
  have hstart (i : Fin 5) : g.degree (g.left i) = 5 := by
    let d := g.degree (g.left i)
    obtain ⟨A, hA⟩ := he i
    let m := ((d : ℤ) - A).natAbs
    have hh : 11 * d * (d + 1) * c ^ 2 = 11880 * m ^ 2 := by
      apply Int.ofNat_inj.mp
      push_cast
      simpa only [d, m, Nat.cast_add, Nat.cast_one, Int.natCast_natAbs, sq_abs] using hA
    have hroot : ((11 * d * (d + 1) * c ^ 2) / 11880).sqrt = m := by
      rw [hh, Nat.mul_div_cancel_left _ (by decide), Nat.sqrt_eq']
    apply edge_square_test _ (hm (g.degree_dvd _)) (g.min_degree _)
      ((g.step i) ▸ g.degree_dvd (g.right i)) _ (hm hc)
    change 11 * d * (d + 1) * c ^ 2 = 11880 * ((11 * d * (d + 1) * c ^ 2) / 11880).sqrt ^ 2
    rw [hroot, hh]
  let targets := univ.image g.right
  let indeg (x : α) := (univ.filter (fun i : Fin 5 => g.right i = x)).card
  have hfiber (i : Fin 5) : indeg (g.right i) = 3 := by
    have hpos : 0 < indeg (g.right i) := card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    have hle : indeg (g.right i) ≤ 5 := by
      simpa [indeg] using card_le_card (filter_subset (fun j : Fin 5 => g.right j = g.right i) univ)
    have hnone (j : Fin 5) : g.left j ≠ g.right i := by
      intro h
      have hr := g.step i
      rw [← h, hstart j, hstart i] at hr
      contradiction
    have h := g.congruence (g.right i)
    rw [g.step i, hstart i] at h
    have hd : (11 : ℤ) ∣ 6 - 2 * (indeg (g.right i) : ℤ) := by
      simpa [hnone, indeg, sub_eq_add_neg] using h
    omega
  have htotal : 5 = targets.card * 3 := calc
    _ = (univ : Finset (Fin 5)).card := by simp
    _ = ∑ x ∈ targets, indeg x := card_eq_sum_card_image g.right univ
    _ = ∑ _ ∈ targets, 3 := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact hfiber i
    _ = _ := by simp
  omega

end Erdos1160.SeedFourteen
