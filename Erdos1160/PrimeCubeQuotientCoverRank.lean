module

public import Erdos1160.PrimeCubeQuotientCoverBounds
import Erdos1160.OrderTwentySeven
import all Erdos1160.OrderTwoHundredSixteenNormal
import all Erdos1160.PrimeCubeQuotientCover
import all Erdos1160.PrimeCubeQuotientCoverBounds

/-!
# Complement ranks and exact bounds for prime-cube quotient covers

Each coded complement embeds in the automorphism group of its Hall
subgroup. When the odd prime is three modulo four, the automorphism
Sylow subgroups improve the complement rank bound to three. At order
twenty-seven, exact Hall subgroup and automorphism orders bound the
number of codes.
-/

public section

open CategoryTheory

namespace Erdos1160

local instance primeCubeQuotientCoverRankPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {p u : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
  (hsize : ∀ (A : FiniteGrp.{0}), Nat.card A = p ^ 3 → ∀ S : Sylow 2 (MulAut A),
    Nat.card S ≤ 2 * p ^ 3)
  (hrank : ∀ (A : FiniteGrp.{0}), Nat.card A = p ^ 3 → ∀ (S : Sylow 2 (MulAut A))
    (L : Subgroup S), Group.rank L ≤ 4)

local notation "Q" => primeCubeQuotientCoverOfSylowBounds p u hp2 hsize hrank

/-- The action of each complement in the prime-cube quotient cover is faithful. -/
theorem primeCubeQuotientCoverOfSylowBounds_action_injective (i : (Q).Index) :
    Function.Injective ((Q).action i) := by
  intro a b hab
  exact Subtype.ext (Subtype.ext hab)

/-- If the characteristic is three modulo four, each coded complement
has rank at most the smaller of three and its order exponent. -/
theorem rank_primeCubeQuotientCoverOfSylowBounds_complement_le_three_of_three_mod_four
    (hp4 : p % 4 = 3) (i : (Q).Index) :
    Group.rank ((Q).complement i) ≤ min 3 u := by
  let A := (Q).kernel i
  let B := (Q).complement i
  let ψ : B →* MulAut A := (Q).action i
  let : Finite (MulAut A) := Finite.of_injective
    (fun f : MulAut A => (f : A → A)) DFunLike.coe_injective
  have hψ : Function.Injective ψ := primeCubeQuotientCoverOfSylowBounds_action_injective hp2 hsize hrank i
  have hB : IsPGroup 2 B := IsPGroup.of_card ((Q).card_complement i)
  have hψtwo := hB.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  obtain ⟨S, hS⟩ := hψtwo.exists_le_sylow
  let L := ψ.range.subgroupOf S.toSubgroup
  let e : B ≃* L := (MonoidHom.ofInjective hψ).trans (Subgroup.subgroupOfEquivOfLe hS).symm
  exact le_min ((Group.rank_congr e).trans_le
    (rank_subgroup_sylow_two_mulAut_prime_cube_le_three_of_three_mod_four hp4
      ((Q).card_kernel i) S L)) (rank_le_of_card_two_pow B ((Q).card_complement i))

/-- The same rank bound holds for the cover constructed from the
prime-cube automorphism bounds. -/
theorem rank_primeCubeQuotientCover_complement_le_three_of_three_mod_four
    (p u : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3)
    (i : (primeCubeQuotientCover p u (by omega)).Index) :
    Group.rank ((primeCubeQuotientCover p u (by omega)).complement i) ≤ min 3 u := by
  exact rank_primeCubeQuotientCoverOfSylowBounds_complement_le_three_of_three_mod_four
    (p := p) (u := u) (by omega) _ _ hp4 i

/-- Five Hall subgroup classes and automorphism Sylow order at most
thirty-two bound the index of the order-twenty-seven cover. -/
theorem card_primeCubeQuotientCover_twenty_seven_le [Fact (Nat.Prime 3)] (u : ℕ) :
    Nat.card (primeCubeQuotientCover 3 u (by decide)).Index ≤ 5 * 32 ^ 4 := by
  classical
  let C := cls '' {A : FiniteGrp.{0} | Nat.card A = 27}
  let : Finite C := (classes_finite 27).to_subtype
  let e : Fin (g 27) ≃ C := (Finite.equivFin C).symm
  have hrep (c : Fin (g 27)) : ∃ A : FiniteGrp.{0}, Nat.card A = 27 ∧ cls A = e c :=
    (e c).property
  unfold primeCubeQuotientCover primeCubeQuotientCoverOfSylowBounds
  dsimp only [PrimeCubeQuotientCover.Index]
  calc
    _ ≤ Nat.card (Σ c : Fin (g 27), _) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    _ = ∑ c : Fin (g 27), _ := Nat.card_sigma
    _ ≤ ∑ _ : Fin (g 27), (32 : ℕ) ^ 4 := by
      apply Finset.sum_le_sum
      intro c _
      rw [Nat.card_fun, Nat.card_fin]
      refine Nat.pow_le_pow_left ?_ _
      refine (sylow_action_bounds_order_twenty_seven ?_ _).1.1
      exact (hrep c).choose_spec.1
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_id, g_twenty_seven]

end Erdos1160

/-- info: 'Erdos1160.primeCubeQuotientCoverOfSylowBounds_action_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.primeCubeQuotientCoverOfSylowBounds_action_injective

/-- info: 'Erdos1160.rank_primeCubeQuotientCoverOfSylowBounds_complement_le_three_of_three_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_primeCubeQuotientCoverOfSylowBounds_complement_le_three_of_three_mod_four

/-- info: 'Erdos1160.rank_primeCubeQuotientCover_complement_le_three_of_three_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_primeCubeQuotientCover_complement_le_three_of_three_mod_four

/-- info: 'Erdos1160.card_primeCubeQuotientCover_twenty_seven_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_primeCubeQuotientCover_twenty_seven_le
