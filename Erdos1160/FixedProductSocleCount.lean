module

public import Erdos1160.PiSimpleOuterAutomorphismOrder
public import Erdos1160.SylowSubgroupInventory

import Erdos1160.NormalSylowTwoNilpotentComplementTail

/-!
# Counting groups with a fixed direct product socle
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- Counting possible outer subgroups of the required order bounds the
number of groups with a specified socle type. -/
theorem gWith_radical_free_of_socle_le_outer_subgroups (S : Type) [Group S] [Finite S]
    (n : ℕ) : gWith (HasRadicalFreeSocleType S) n ≤
      Nat.card {U : Subgroup (OuterAutomorphismGroup S) // Nat.card U = n / Nat.card S} := by
  classical
  let I := {U : Subgroup (OuterAutomorphismGroup S) // Nat.card U = n / Nat.card S}
  let model (U : I) := cls (FiniteGrp.of (U.1.comap (outerAutomorphismProjection S)))
  have hcover : classesWith (HasRadicalFreeSocleType S) n ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, hrad, ⟨e⟩⟩, rfl⟩
    obtain ⟨U, ⟨eG⟩, ⟨eU⟩⟩ := exists_outer_subgroup_model_of_socle hrad e
    have hUcard : Nat.card U = n / Nat.card S := by
      rw [← Nat.card_congr eU.toEquiv, ← (socle G).index_eq_card,
        (socle G).index_eq_card_div, hG, Nat.card_congr e.toEquiv]
    exact ⟨⟨U, hUcard⟩, ((cls_eq_iff G _).mpr ⟨eG⟩).symm⟩
  exact (Set.ncard_le_ncard hcover (Set.finite_range model)).trans
    (Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective)

/-- Count the groups of order `n` with a fixed product of simple socle
factors whose outer automorphism orders are at most their squares. -/
theorem gWith_radical_free_of_product_socle_le
    {ι : Type} [Fintype ι] [DecidableEq ι] (G : ι → Type)
    [∀ i, Group (G i)] [∀ i, Finite (G i)] [∀ i, IsSimpleGroup (G i)]
    (hNonabelian : ∀ i, ¬ IsMulCommutative (G i))
    (hsize : ∀ i, Nat.card (OuterAutomorphismGroup (G i)) ≤ Nat.card (G i) ^ 2)
    (h₄ : 4 ^ Nat.card ι ≤ Nat.card (∀ i, G i))
    (n : ℕ) (hn : 0 < n) (hd : Nat.card (∀ i, G i) ∣ n) :
    gWith (HasRadicalFreeSocleType (∀ i, G i)) n ≤
      n ^ (2 * (n / Nat.card (∀ i, G i)).primeFactorsList.length + 2 * Nat.card ι) := by
  let S := ∀ i, G i
  let X := OuterAutomorphismGroup S
  let D := Nat.card S
  let k := Nat.card ι
  let l := n / D
  let t := l.primeFactorsList.length
  let z := l.primeFactors.card
  have hDl : D * l = n := Nat.mul_div_cancel' hd
  have hl : 0 < l := Nat.pos_of_ne_zero fun h => by
    rw [h, Nat.mul_zero] at hDl
    exact hn.ne' hDl.symm
  have hzt : z ≤ t := List.toFinset_card_le l.primeFactorsList
  have hB (p : ℕ) (hp : p ∈ l.primeFactors) (Q : Sylow p X) : Nat.card Q ≤ D ^ 2 * 2 ^ k := by
    let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
    exact card_sylow_outer_pi_le_square_mul_two_pow G hNonabelian hsize Q
  have hX : Nat.card X ≤ D ^ 2 * k.factorial :=
    card_outer_pi_le_square_mul_factorial G hNonabelian hsize
  calc
    _ ≤ Nat.card {U : Subgroup X // Nat.card U = l} :=
      gWith_radical_free_of_socle_le_outer_subgroups S n
    _ ≤ Nat.card X ^ z * (D ^ 2 * 2 ^ k) ^ (t - z) :=
      card_subgroups_of_order_le_sylow_bounds_shortened X l _ hB
    _ ≤ (D ^ 2 * k.factorial) ^ z * (D ^ 2 * 2 ^ k) ^ (t - z) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hX _)
    _ ≤ D ^ (2 * t + k) * l ^ (2 * k) :=
      outer_socle_inventory_bound h₄ (two_pow_primeFactorsList_length_le hl.ne')
        (primeFactors_card_factorial_le hl) hzt
    _ ≤ D ^ (2 * t + 2 * k) * l ^ (2 * t + 2 * k) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.card_pos (α := S)) (by omega))
        (Nat.pow_le_pow_right hl (by omega))
    _ = _ := by rw [← mul_pow, hDl]

end Erdos1160

/-- info: 'Erdos1160.gWith_radical_free_of_product_socle_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_radical_free_of_product_socle_le
