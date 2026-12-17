module

public import Erdos1160.CrossSylowAction
public import Erdos1160.SylowMarkedTwoGenerators
public import Erdos1160.PrimeOrderPermutationInventory
import all Erdos1160.Order1260SimpleDivisors
import Mathlib.GroupTheory.SpecificGroups.Alternating

@[expose] public section

open Subgroup Equiv Finset

namespace Erdos1160.SeedFourteen

private theorem nonsolvable_of_simple_composite_even (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (h2 : 2 ∣ Nat.card G) (hgt : 2 < Nat.card G) : ¬ Group.IsSolvable G := by
  intro h
  let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
  have h := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp h2
  omega

private theorem faithful_at_sylow_count {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    {p d : ℕ} [Fact p.Prime] (P : Sylow p G) (hgt : 1 < d) (h : Nat.card (Sylow p G) = d) :
    ∃ f : G →* Perm (Fin d), Function.Injective f := by
  let N := normalizer (P : Set G)
  have hi : N.index = d := P.card_eq_index_normalizer.symm.trans h
  have hn : N ≠ ⊤ := by intro he; rw [he, index_top] at hi; omega
  exact exists_embedding_of_simple_subgroup_index N hn hi

private theorem faithful_of_square_count {n p m d : ℕ} [Fact p.Prime]
    (hn : n = p ^ 2 * m) (hc : ¬p ∣ m) (hp : p ∣ n) (h2 : 2 ∣ n) (hgt : 2 < n) (hd : 1 < d)
    (htest : ∀ r ∈ m.divisors, 1 < r → r ≡ 1 [MOD p] →
      ¬ (m / r).Coprime ((p ^ 2 - 1) * (p ^ 2 - p)) → r = d)
    (G : FiniteGrp.{0}) (hi : IsSimpleGroup G) (hG : Nat.card G = n) :
    ∃ f : G →* Perm (Fin d), Function.Injective f := by
  let : IsSimpleGroup G := hi
  let P : Sylow p G := default
  have hns := nonsolvable_of_simple_composite_even G (by rw [hG]; exact h2) (hG ▸ hgt)
  obtain ⟨hP,hI⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (hG.trans hn) hc
  obtain ⟨hr,hpos,hm,_⟩ := cross_sylow_count P (hG ▸ hp) hns hI
  exact faithful_at_sylow_count P hd (htest _ hr hpos hm (actual_prime_square_normalizer_not_coprime P hP hI hns))

set_option maxRecDepth 8192 in
theorem gWith_order8820_simple_le :
    gWith (fun G => IsSimpleGroup G) 8820 ≤ 3847810313944973376 := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp := card_prime_order_permutations_le_type_sum (d := 15) Nat.prime_five
  simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at hp
  have hcard : Nat.card {x : Perm (Fin 15) // orderOf x = 5} ≤ 1961583624 := hp.trans (by decide +kernel)
  apply (gWith_simple_le_marked_sylow_two_generators (A := Perm (Fin 15)) (u := 49) Nat.prime_seven
    Nat.prime_five (by decide) ?_ ?_ (by decide +kernel) ?_).trans (Nat.pow_le_pow_left hcard 2)
  · intro G hG P
    exact (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 180) hG (by decide)).1
  · rw [Nat.card_perm,Nat.card_fin]
    decide
  · exact faithful_of_square_count (p := 7) (m := 180) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem gWith_order15400_simple_le :
    gWith (fun G => IsSimpleGroup G) 15400 ≤ 13168189440000 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp := card_prime_order_permutations_le_type_sum (d := 11) (p := 11) (by decide)
  simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at hp
  have hcard : Nat.card {x : Perm (Fin 11) // orderOf x = 11} ≤ 3628800 := hp.trans (by decide +kernel)
  apply (gWith_simple_le_marked_sylow_two_generators (A := Perm (Fin 11)) (u := 25) Nat.prime_five
    (by decide : Nat.Prime 11) (by decide) ?_ ?_ (by decide +kernel) ?_).trans (Nat.pow_le_pow_left hcard 2)
  · intro G hG P
    exact (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 616) hG (by decide)).1
  · rw [Nat.card_perm,Nat.card_fin]
    decide
  · exact faithful_of_square_count (p := 5) (m := 616) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
theorem gWith_order15360_simple_le :
    gWith (fun G => IsSimpleGroup G) 15360 ≤ 107112874716225 := by
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let A := alternatingGroup (Fin 15)
  have hp := card_prime_order_permutations_le_type_sum (d := 15) Nat.prime_two
  simp_rw [Perm.card_of_cycleType, Fintype.card_fin] at hp
  have hcard : Nat.card {x : Perm (Fin 15) // orderOf x = 2} ≤ 10349535 := hp.trans (by decide +kernel)
  let code (z : {x : A // orderOf x = 2}) : {x : Perm (Fin 15) // orderOf x = 2} :=
    ⟨z.val.val,(Subgroup.orderOf_coe z.val).trans z.property⟩
  have hsub := Nat.card_le_card_of_injective code (fun _ _ h => Subtype.ext (Subtype.ext
    (congrArg (fun x : {x : Perm (Fin 15) // orderOf x = 2} => x.val) h)))
  apply (gWith_simple_le_marked_sylow_two_generators (A := A) (u := 1024) Nat.prime_two Nat.prime_two
    (by decide) ?_ ?_ (by decide +kernel) ?_).trans (Nat.pow_le_pow_left (hsub.trans hcard) 2)
  · intro G hG P
    exact (sylow_card_index_of_card_eq_prime_pow_mul P (a := 10) (k := 15) hG (by decide)).1
  · change ¬ 2 ∣ Nat.card (alternatingGroup (Fin 15)) / 1024
    rw [nat_card_alternatingGroup,Nat.card_fin]
    decide
  · intro G hi hG
    let : IsSimpleGroup G := hi
    have hns := nonsolvable_of_simple_composite_even G (by rw [hG];decide) (by rw [hG];decide)
    let P : Sylow 2 G := default
    obtain ⟨_,hI⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 10) (k := 15) hG (by decide)
    obtain ⟨hr,hpos,hm,hfac⟩ := cross_sylow_count P (by rw [hG];decide) hns hI
    rw [hG] at hfac
    have tt : ∀ r ∈ (15 : ℕ).divisors, 1 < r → 15360 ∣ r.factorial → r = 15 := by decide +kernel
    obtain ⟨f,hf⟩ := faithful_at_sylow_count P (by decide : 1 < 15) (tt _ hr hpos hfac)
    let g := f.codRestrict A (fun x => Perm.mem_alternatingGroup.mpr
      (sign_eq_one_of_simple_of_two_lt_card (by rw [hG];decide) f x))
    exact ⟨g,fun _ _ h => hf (congrArg Subtype.val h)⟩

end Erdos1160.SeedFourteen
