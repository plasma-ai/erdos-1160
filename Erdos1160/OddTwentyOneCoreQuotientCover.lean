module

public import Erdos1160.OddTwentyOneCombinedCoreTail
public import Erdos1160.OddTwentyOneHall

import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.SolvableOddCoreQuotient
import Mathlib.GroupTheory.Complement

/-!
# Bounded quotient models at odd part twenty-one
-/

@[expose] public section

namespace Erdos1160

open Equiv

local instance oddTwentyOneCoreQuotientCoverPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A group of odd part twenty-one factors over a Sylow two subgroup
and a subgroup of order twenty-one. -/
theorem exists_sylow_hall_complement_of_odd_twenty_one
    {Q : Type*} [Group Q] [Finite Q] {u : ℕ} (hQ : Nat.card Q = 2 ^ u * 21) :
    ∃ T H : Subgroup Q, Nat.card T = 2 ^ u ∧ Nat.card H = 21 ∧ T.IsComplement' H := by
  let T : Sylow 2 Q := Classical.choice inferInstance
  have hT := (sylow_card_index_of_card_eq_prime_pow_mul T hQ (by decide)).1
  obtain ⟨H, hH⟩ := exists_subgroup_card_twenty_one_of_card_two_pow_mul_twenty_one hQ
  refine ⟨T.toSubgroup, H, hT, hH, Subgroup.isComplement'_of_coprime ?_ ?_⟩
  · rw [hT, hH, hQ]
  · rw [hT, hH]
    exact (by decide : Nat.Coprime 2 21).pow_left _

/-- Two Hall generators and the generators of the binary factor
generate a group of odd part twenty-one. -/
theorem rank_le_binary_exponent_add_two_of_odd_twenty_one
    {Q : Type*} [Group Q] [Finite Q] {u : ℕ} (hQ : Nat.card Q = 2 ^ u * 21) :
    Group.rank Q ≤ u + 2 := by
  classical
  obtain ⟨T, H, hT, hH, hTH⟩ := exists_sylow_hall_complement_of_odd_twenty_one hQ
  obtain ⟨X, hX, hx⟩ := Group.rank_spec T
  obtain ⟨Y, hY, hy⟩ := Group.rank_spec H
  let W := X.image T.subtype ∪ Y.image H.subtype
  have hgen : Subgroup.closure (W : Set Q) = ⊤ := by
    rw [Finset.coe_union, Subgroup.closure_union, Finset.coe_image, Finset.coe_image,
      ← MonoidHom.map_closure, ← MonoidHom.map_closure, hx, hy, Subgroup.map_top,
      Subgroup.map_top, Subgroup.range_subtype, Subgroup.range_subtype]
    refine top_unique fun x _ => ?_
    obtain ⟨y, rfl⟩ := hTH.2 x
    exact (T ⊔ H).mul_mem ((show T ≤ T ⊔ H from le_sup_left) y.1.property)
      ((show H ≤ T ⊔ H from le_sup_right) y.2.property)
  have hX' : (X.image T.subtype).card ≤ Group.rank T := Finset.card_image_le.trans_eq hX
  have hY' : (Y.image H.subtype).card ≤ Group.rank H := Finset.card_image_le.trans_eq hY
  exact (Group.rank_le hgen).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hX'.trans (rank_le_of_card_two_pow T hT))
      (hY'.trans (rank_le_two_of_card_twenty_one hH))))

/-- The largest normal binary subgroup has been factored out. -/
def OddTwentyOneCoreQuotient (Q : FiniteGrp.{0}) : Prop :=
  ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥

/-- The Sylow core quotient retains the odd part and has binary exponent
at most eighteen. -/
theorem exists_odd_twenty_one_binary_core_quotient
    {E : FiniteGrp.{0}} (P : Sylow 2 E) {a : ℕ} (hE : Nat.card E = 2 ^ a * 21) :
    ∃ r u : ℕ, r + u = a ∧ u ≤ 18 ∧ Nat.card P.normalCore = 2 ^ r ∧
      Nat.card (E ⧸ P.normalCore) = 2 ^ u * 21 ∧
      OddTwentyOneCoreQuotient (FiniteGrp.of (E ⧸ P.normalCore)) := by
  obtain ⟨u, _, hQ, _⟩ := exists_card_sylow_core_quotient P hE (by decide)
  obtain ⟨r, hr⟩ := (P.isPGroup'.to_le P.normalCore_le).exists_card_eq
  have hsum : r + u = a := by
    have hprod := P.normalCore.card_mul_index
    rw [hr, P.normalCore.index_eq_card, hQ, ← mul_assoc, ← pow_add, hE] at hprod
    exact Nat.pow_right_injective (by decide)
      (Nat.eq_of_mul_eq_mul_right (by decide) hprod)
  have hcore : OddTwentyOneCoreQuotient (FiniteGrp.of (E ⧸ P.normalCore)) :=
    fun N hN hp => @normal_pgroup_eq_bot_sylowCore_quotient E _ 2 _ P N hN hp
  exact ⟨r, u, hsum, binary_exponent_le_eighteen_of_odd_twenty_one_core_free hQ hcore, hr, hQ, hcore⟩

/-- At most twenty generators in a faithful degree-twenty-one action
give a common bound for the bounded quotient classes at each order. -/
theorem gWith_odd_twenty_one_core_quotient_le {u : ℕ} (hu : u ≤ 18) :
    gWith OddTwentyOneCoreQuotient (2 ^ u * 21) ≤ 2 ^ 1320 := by
  have hsub : gWith OddTwentyOneCoreQuotient (2 ^ u * 21) ≤
      gWith (fun Q => (∃ f : Q →* Perm (Fin 21), Function.Injective f) ∧ Group.rank Q ≤ 20)
        (2 ^ u * 21) := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro Q ⟨hQ, hcore⟩
    exact ⟨hQ, exists_injective_perm_twenty_one_of_trivial_binary_core hQ hcore,
      (rank_le_binary_exponent_add_two_of_odd_twenty_one hQ).trans (by omega)⟩
  calc
    _ ≤ _ := hsub
    _ ≤ (21 : ℕ).factorial ^ 20 := gWith_of_embeds_perm_rank_le 21 (2 ^ u * 21) 20
    _ ≤ (2 ^ 66) ^ 20 := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [← pow_mul]

end Erdos1160

/-- info: 'Erdos1160.exists_odd_twenty_one_binary_core_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_odd_twenty_one_binary_core_quotient

/-- info: 'Erdos1160.gWith_odd_twenty_one_core_quotient_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_odd_twenty_one_core_quotient_le
