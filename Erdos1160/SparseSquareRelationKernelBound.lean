module

public import Erdos1160.SparseSquarePairRelations
public import Erdos1160.SparseSquareQuotientSize

/-!
# The central relation kernel of a sparse-square quotient

Fourth powers, one square commutator for each pair, and one swap error for
each pair generate the central elementary abelian kernel.
-/

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- A sparse-square quotient of order `2^(2*d)` has central elementary
abelian relation kernel of order at most `2^(d*d)` under the pair relations. -/
theorem card_sparse_square_relation_kernel_le {G : Type*} [Group G] [Finite G]
    {d : ℕ} (x : Fin d → G) (hgen : closure (Set.range x) = ⊤) (N : Subgroup G)
    (hNcenter : N ≤ center G) (hNorder : ∀ z ∈ N, z ^ 2 = 1)
    (hcard : Nat.card (G ⧸ N) = 2 ^ (2 * d))
    (hfour : ∀ i, x i ^ 4 ∈ N) (hcommute : ∀ i j, Commute (x i ^ 2) (x j ^ 2))
    (hsq : ∀ i j, ⁅x i ^ 2, x j⁆ ∈ N)
    (hpair : ∀ i j, i < j → ∃ (a b : ℕ) (r : G), r ∈ N ∧
      ⁅x i, x j⁆ = (x i ^ 2) ^ a * (x j ^ 2) ^ b * r) :
    Nat.card N ≤ 2 ^ (d * d) := by
  classical
  choose a b r hr hswap using hpair
  let v (ij : Fin d × Fin d) : G :=
    if h : ij.1 < ij.2 then r ij.1 ij.2 h
    else if ij.2 < ij.1 then ⁅x ij.1 ^ 2, x ij.2⁆
    else x ij.1 ^ 4
  let L := closure (Set.range v)
  have hLN : L ≤ N := by
    apply (closure_le _).mpr
    rintro _ ⟨ij, rfl⟩
    dsimp [v]
    split
    · exact hr _ _ _
    · split
      · exact hsq _ _
      · exact hfour _
  let : L.Normal := normal_of_le_center (hLN.trans hNcenter)
  have hfourL (i : Fin d) : x i ^ 4 ∈ L := by
    apply subset_closure
    exact ⟨(i, i), by simp [v]⟩
  have hsqL : ∀ i j, ⁅x i ^ 2, x j⁆ ∈ L := by
    apply square_commutators_mem_of_sparse_pairs x L hfourL
    intro i j hij
    have hc : ⁅x j ^ 2, x i⁆ ∈ L := by
      apply subset_closure
      exact ⟨(j, i), by simp [v, hij, not_lt_of_gt hij]⟩
    exact ⟨hcommute i j, hNcenter (hsq j i), hNorder _ (hsq j i), hc,
      a i j hij, b i j hij, r i j hij, hNcenter (hr i j hij),
      hNorder _ (hr i j hij), hswap i j hij⟩
  have herrorL (i j : Fin d) (hij : i < j) : r i j hij ∈ L := by
    apply subset_closure
    exact ⟨(i, j), by simp [v, hij]⟩
  let π := QuotientGroup.mk' L
  let y := π ∘ x
  have hgenQ : closure (Set.range y) = ⊤ := by
    rw [Set.range_comp, ← MonoidHom.map_closure, hgen, Subgroup.map_top]
    exact MonoidHom.range_eq_top.mpr (QuotientGroup.mk'_surjective L)
  have hcentral (i : Fin d) : y i ^ 2 ∈ center (G ⧸ L) := by
    have hs : closure (Set.range y) ≤ centralizer ({y i ^ 2} : Set (G ⧸ L)) := by
      apply (closure_le _).mpr
      rintro _ ⟨j, rfl⟩
      change y j ∈ centralizer ({y i ^ 2} : Set (G ⧸ L))
      rw [mem_centralizer_singleton_iff, eq_comm, ← commutatorElement_eq_one_iff_mul_comm]
      change ⁅π (x i) ^ 2, π (x j)⁆ = 1
      rw [← map_pow, ← map_commutatorElement, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact hsqL i j
    rw [hgenQ] at hs
    exact mem_center_iff.mpr fun z => mem_centralizer_singleton_iff.mp (hs (mem_top z))
  have horder (i : Fin d) : (y i ^ 2) ^ 2 = 1 := by
    change (π (x i) ^ 2) ^ 2 = 1
    rw [← pow_mul, ← map_pow, ← MonoidHom.mem_ker, QuotientGroup.ker_mk']
    exact hfourL i
  let C := closure (Set.range fun i => y i ^ 2)
  have hforward (i j : Fin d) (hij : i < j) : ⁅y i, y j⁆ ∈ C := by
    have hkill : π (r i j hij) = 1 := by
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact herrorL i j hij
    change ⁅π (x i), π (x j)⁆ ∈ C
    rw [← map_commutatorElement, hswap i j hij, map_mul, map_mul, hkill, mul_one, map_pow,
      map_pow, map_pow, map_pow]
    have hi : y i ^ 2 ∈ C := subset_closure ⟨i, rfl⟩
    have hj : y j ^ 2 ∈ C := subset_closure ⟨j, rfl⟩
    exact C.mul_mem (C.pow_mem hi _) (C.pow_mem hj _)
  have hcomm : ∀ i j, ⁅y i, y j⁆ ∈ C := by
    intro i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact hforward i j hlt
    · rw [commutatorElement_self]
      exact C.one_mem
    · simpa only [commutatorElement_inv] using C.inv_mem (hforward j i hgt)
  have hquot := card_le_two_pow_of_sparse_square_relations y hgenQ hcentral horder hcomm
  have hLcard := card_closure_range_le_two_pow v (hLN.trans hNcenter) (fun z hz => hNorder z (hLN hz))
  rw [Nat.card_prod, Nat.card_fin] at hLcard
  let : N.Normal := normal_of_le_center hNcenter
  have hmul : 2 ^ (2 * d) * Nat.card N ≤ 2 ^ (2 * d) * 2 ^ (d * d) := calc
    _ = Nat.card G := hcard ▸ N.card_eq_card_quotient_mul_card_subgroup.symm
    _ = Nat.card (G ⧸ L) * Nat.card L := L.card_eq_card_quotient_mul_card_subgroup
    _ ≤ _ := Nat.mul_le_mul hquot hLcard
  exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos _)

end Erdos1160

/-- info: 'Erdos1160.card_sparse_square_relation_kernel_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_sparse_square_relation_kernel_le
