module

public import Erdos1160.IndexPrimeTwoGeneratorCount
public import Erdos1160.PrimeOrderPermutationInventory
public import Mathlib.GroupTheory.Rank
import all Erdos1160.Order4032NonsolvableCount
import all Erdos1160.Order2160DegreeTenCount
import all Erdos1160.DihedralBinaryKernelCount
import Erdos1160.SeedThirteenPrimeSocleDivisors

@[expose] public section

open Finset Subgroup Equiv

namespace Erdos1160.SeedThirteen

/-- A maximal subgroup with two generators requires one additional generator for the full group. -/
theorem rank_le_three_of_coatom_rank_two {G : Type} [Group G] [Finite G]
    (H : Subgroup G) (hc : IsCoatom H) (hr : Group.rank H ≤ 2) : Group.rank G ≤ 3 := by
  classical
  obtain ⟨S, hS, hg⟩ := Group.rank_spec H
  obtain ⟨z, hz⟩ : ∃ z : G, z ∉ H := by
    by_contra! he
    exact hc.1 (top_le_iff.mp (fun z _ => he z))
  let T := S.image H.subtype
  let U := insert z T
  have hT : closure (T : Set G) = H := by
    rw [show (T : Set G) = H.subtype '' (S : Set H) from Finset.coe_image, ← MonoidHom.map_closure, hg,
      ← MonoidHom.range_eq_map, H.range_subtype]
  have hle : H < closure (U : Set G) := by
    refine lt_of_le_not_ge (hT ▸ closure_mono (Finset.coe_subset.mpr (Finset.subset_insert _ _))) ?_
    intro h
    exact hz (h (subset_closure (Finset.mem_insert_self _ _)))
  exact (Group.rank_le (hc.2 _ hle)).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_image_le.trans (hS.le.trans hr)) 1))

theorem card_mulAut_simple_4032_le (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 4032)
    (hn : ¬ Group.IsSolvable G) : Nat.card (MulAut G) ≤ 65548320768 := by
  obtain ⟨_, _, H, hc, ⟨e⟩⟩ := order4032_has_maximal_dihedral_mover G hG hn
  have hH : Nat.card H = 14 := (Nat.card_congr e.toEquiv).symm.trans (DihedralGroup.nat_card (n := 7))
  obtain ⟨s, hs, hcard⟩ := extend_generators (∅ : Finset H)
  have hbound : Group.rank H ≤ 2 := (Group.rank_le hs).trans (by
    simpa only [Finset.card_empty, Finset.coe_empty, Subgroup.closure_empty, Subgroup.index_bot,
      hH, Nat.zero_add, show (14 : ℕ).primeFactorsList.length = 2 by decide +kernel] using hcard)
  have h := (card_mulAut_le_card_pow_rank G).trans (Nat.pow_le_pow_right Nat.card_pos
    (rank_le_three_of_coatom_rank_two H hc hbound))
  simpa only [hG] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem gWith_order2160_simple_le : gWith (fun G => IsSimpleGroup G) 2160 ≤ 247269335040 := by
  have hp : Nat.card {z : Perm (Fin 10) // orderOf z = 5} ≤ 78624 := by
    have h := card_prime_order_permutations_le_type_sum (d := 10) Nat.prime_five
    simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at h
    exact h.trans (by decide +kernel)
  apply (gWith_simple_le_index_prime_sylow_two_generators (A := Perm (Fin 10)) (p := 3) (q := 5)
    (u := 27) (a := 4) (by decide) (by decide) (by decide) ?_ ?_ (by decide +kernel) (by decide)
    ?_ ?_).trans
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp 2)).trans_eq (by decide)
  · intro G hG P
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 80) hG (by decide)).1
  · intro P
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have ha : Nat.card (Perm (Fin 10)) = 3 ^ 4 * 44800 := by rw [Nat.card_perm, Nat.card_fin]; decide
    exact (sylow_card_index_of_card_eq_prime_pow_mul P (a := 4) ha (by decide)).1
  · rw [← socleFactoredDivisors_eq]
    decide +kernel
  · intro G hi hG
    let : IsSimpleGroup G := hi
    have hn : ¬ Group.IsSolvable G := by
      intro hh
      let : IsMulCommutative G := ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hh⟩⟩
      have hprime : (Nat.card G).Prime := IsSimpleGroup.prime_card
      rw [hG] at hprime
      exact (by decide : ¬ Nat.Prime 2160) hprime
    obtain ⟨H, hcore, hidx⟩ := order2160_radical_free_index_ten hG (by
      intro N hN hsol
      let : N.Normal := hN
      exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal N).resolve_right fun he => by
        let : Group.IsSolvable (⊤ : Subgroup G) := he ▸ hsol
        exact hn (Group.isSolvable_of_surjective (f := (Subgroup.topEquiv (G := G)).toMonoidHom)
          (Subgroup.topEquiv (G := G)).surjective))
    obtain ⟨f, _, hf, _⟩ := order2160_marked_embedding G hG H hcore hidx
    exact ⟨f, hf⟩

end Erdos1160.SeedThirteen
