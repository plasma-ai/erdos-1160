module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
public import Mathlib.GroupTheory.PGroup
import Mathlib.Tactic.NormNum

@[expose] public section

namespace Erdos1160

open Equiv

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A fixed-point-free permutation of order dividing three on nine points
has an even centralizer of order 81. -/
theorem card_even_centralizer_of_three_on_nine (hcard : Fintype.card α = 9) {σ : Perm α}
    (hpow : σ ^ 3 = 1) (hfix : ∀ x, σ x ≠ x) :
    Nat.card (Perm.sign.comp (Subgroup.centralizer {σ}).subtype).ker = 81 := by
  classical
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let C := Subgroup.centralizer {σ}
  let s : C →* ℤˣ := Perm.sign.comp C.subtype
  change Nat.card s.ker = 81
  have hsupp : σ.support.card = 9 := by
    rw [show σ.support = Finset.univ from Finset.eq_univ_of_forall fun x =>
      Perm.mem_support.mpr (hfix x), Finset.card_univ, hcard]
  have ht := Perm.cycleType_of_pow_prime_eq_one hpow
  have hsum := σ.sum_cycleType
  rw [ht, Multiset.sum_replicate, nsmul_eq_mul, hsupp] at hsum
  change σ.cycleType.card * 3 = 9 at hsum
  have hsize : σ.cycleType.card = 3 := by omega
  have htype : σ.cycleType = Multiset.replicate 3 3 := by
    simpa only [hsize] using ht
  have hC : Nat.card C = 162 := by
    change Nat.card (Subgroup.centralizer {σ}) = 162
    rw [Perm.nat_card_centralizer, hcard, htype]
    norm_num [Multiset.replicate_succ, Nat.factorial]
  have hnot : ¬ C ≤ alternatingGroup α := by
    intro h
    have h3 := (Perm.centralizer_le_alternating_iff.mp h).2.2 3
    rw [htype] at h3
    norm_num at h3
  obtain ⟨x, hx, hsx⟩ := IsConcreteLE.not_le_iff_exists.mp hnot
  let y : C := ⟨x, hx⟩
  have hsy : s y ≠ 1 := fun h => hsx (Perm.mem_alternatingGroup.mpr h)
  have htwo : 2 ≤ Nat.card s.range := Finite.one_lt_card_iff_nontrivial.mpr
    ⟨⟨⟨s y, ⟨y, rfl⟩⟩, 1, fun h => hsy (congrArg Subtype.val h)⟩⟩
  have hle : Nat.card s.range ≤ 2 := by
    simpa [Nat.card_eq_fintype_card, Fintype.card_units_int] using s.range.card_le_card_group
  have hrange : Nat.card s.range = 2 := by omega
  have hmul := s.ker.card_mul_index
  rw [Subgroup.index_ker, hrange, hC] at hmul
  omega

/-- info: 'Erdos1160.card_even_centralizer_of_three_on_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms card_even_centralizer_of_three_on_nine

/-- A faithful even action on nine points with fixed-point-free elements of
order three gives a 3-group centralizer for each such element. -/
theorem isPGroup_centralizer_of_order_three_on_nine {G : Type*} [Group G]
    (f : G →* Perm α) (hf : Function.Injective f) (hcard : Fintype.card α = 9)
    (heven : ∀ g, Perm.sign (f g) = 1) {z : G} (hz : orderOf z = 3) (hfix : ∀ x, f z x ≠ x) :
    IsPGroup 3 (Subgroup.centralizer {z}) := by
  have hp : f z ^ 3 = 1 := by
    rw [← map_pow, ← hz, pow_orderOf_eq_one, map_one]
  let C := Subgroup.centralizer {f z}
  let s : C →* ℤˣ := Perm.sign.comp C.subtype
  let φ : Subgroup.centralizer {z} →* C :=
    (f.comp (Subgroup.centralizer {z}).subtype).codRestrict C
      (fun y => Subgroup.mem_centralizer_singleton_iff.mpr <|
        (show Commute (y : G) z from Subgroup.mem_centralizer_singleton_iff.mp y.property).map f)
  let ψ : Subgroup.centralizer {z} →* s.ker :=
    φ.codRestrict s.ker (fun y => heven y)
  have hinj : Function.Injective ψ := by
    intro y w h
    exact Subtype.ext (hf (congrArg (fun u : s.ker => (u.1 : Perm α)) h))
  apply IsPGroup.of_card_dvd_pow (n := 4)
  have hd := Subgroup.card_dvd_of_injective ψ hinj
  rw [show Nat.card s.ker = 81 from card_even_centralizer_of_three_on_nine hcard hp hfix] at hd
  exact hd

/-- info: 'Erdos1160.isPGroup_centralizer_of_order_three_on_nine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isPGroup_centralizer_of_order_three_on_nine

end Erdos1160
