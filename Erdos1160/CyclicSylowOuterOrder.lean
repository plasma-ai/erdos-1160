module

public import Erdos1160.BinaryCoreRadicalSmallQuotient
public import Erdos1160.FixedSocleOuterCount
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! # Cyclic Sylow subgroups of outer automorphism groups -/

@[expose] public section

namespace Erdos1160

private theorem prime_part_lcm_le_of_members_le {p d : ℕ} (_hp : p.Prime) (hd : 0 < d) (s : Multiset ℕ)
    (hs : ∀ k ∈ s, 0 < k ∧ k ≤ d) : p ^ s.lcm.factorization p ≤ d := by
  induction s using Multiset.induction_on with
  | empty => simpa using (show 1 ≤ d by omega)
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    have hrest (k : ℕ) (hk : k ∈ s) := hs k (Multiset.mem_cons_of_mem hk)
    have hs0 : s.lcm ≠ 0 := by
      intro hz
      exact (Nat.lt_irrefl 0) (hrest 0 ((Multiset.lcm_eq_zero_iff s).mp hz)).1
    rw [Multiset.lcm_cons, lcm_eq_nat_lcm, Nat.factorization_lcm ha.1.ne' hs0, Finsupp.sup_apply]
    rcases le_total (a.factorization p) (s.lcm.factorization p) with h | h
    · rw [sup_eq_right.mpr h]
      exact ih hrest
    · rw [sup_eq_left.mpr h]
      exact (Nat.ordProj_le p ha.1.ne').trans ha.2

/-- The prime part of the order of a permutation cannot exceed its degree. -/
theorem prime_part_orderOf_perm_le_card {p : ℕ} (hp : p.Prime) {X : Type*} [Finite X] [Nonempty X]
    (f : Equiv.Perm X) : p ^ (orderOf f).factorization p ≤ Nat.card X := by
  classical
  let := Fintype.ofFinite X
  rw [← Equiv.Perm.lcm_cycleType]
  apply prime_part_lcm_le_of_members_le hp Nat.card_pos
  intro k hk
  refine ⟨(Nat.zero_lt_one.trans (Equiv.Perm.one_lt_of_mem_cycleType hk)), ?_⟩
  exact (Equiv.Perm.le_card_support_of_mem_cycleType hk).trans (by simpa only [Nat.card_eq_fintype_card] using f.support.card_le_univ)

/-- A cyclic Sylow subgroup in any subgroup of Out(S) has order at most the order of S. -/
theorem card_cyclic_sylow_of_outer_embedding_le {p : ℕ} [Fact p.Prime]
    {S A : Type*} [Group S] [Finite S] [Group A] [Finite A]
    (f : A →* OuterAutomorphismGroup S) (hf : Function.Injective f) (P : Sylow p A) (hP : IsCyclic P) :
    Nat.card P ≤ Nat.card S := by
  classical
  let : Finite (MulAut S) := Finite.of_injective (fun a : MulAut S => (a : S → S)) DFunLike.coe_injective
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp hP
  obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective (MulAut.conj (G := S)).range (f (x : A))
  have hdvd := orderOf_map_dvd (outerAutomorphismProjection S) u
  change orderOf (outerAutomorphismProjection S u) ∣ orderOf u at hdvd
  change outerAutomorphismProjection S u = f (x : A) at hu
  rw [hu, orderOf_injective f hf, Subgroup.orderOf_coe, hx, P.card_eq_multiplicity] at hdvd
  let a : MulAut S →* Equiv.Perm S :=
    { toFun := fun t => t.toEquiv
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hai : Function.Injective a := fun _ _ h => DFunLike.ext _ _ fun x => Equiv.congr_fun h x
  have hb := prime_part_orderOf_perm_le_card (Fact.out : p.Prime) (a u)
  rw [orderOf_injective a hai] at hb
  rw [P.card_eq_multiplicity]
  exact (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (((Fact.out : p.Prime).pow_dvd_iff_le_factorization (orderOf_pos u).ne').mp hdvd)).trans hb

/-- The full order of the socle controls the binary part of a cyclic Sylow outer quotient. -/
theorem binaryPartAtMostOddSquare_of_cyclic_outer_sylow {D : Type*} [Group D] [Finite D]
    (hrad : ∀ N : Subgroup D, N.Normal → Group.IsSolvable N → N = ⊥)
    (hbalance : (ordProj[2] (Nat.card (socle D))) ^ 3 ≤ Nat.card (socle D))
    (P : Sylow 2 (D ⧸ socle D)) (hP : IsCyclic P) : BinaryPartAtMostOddSquare (Nat.card D) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨U, _, ⟨e⟩⟩ := exists_outer_subgroup_model_of_socle hrad (MulEquiv.refl (socle D))
  let f := U.subtype.comp e.toMonoidHom
  have hu := card_cyclic_sylow_of_outer_embedding_le f (U.subtype_injective.comp e.injective) P hP
  rw [P.card_eq_multiplicity] at hu
  have hs : ordProj[2] (Nat.card (socle D)) ^ 2 ≤ oddPart (Nat.card (socle D)) := by
    apply Nat.le_of_mul_le_mul_right (c := ordProj[2] (Nat.card (socle D))) _ (Nat.two_pow_pos _)
    rw [← pow_succ, mul_comm (oddPart _), two_pow_mul_oddPart]
    exact hbalance
  change ordProj[2] (Nat.card D) ≤ oddPart (Nat.card D) ^ 2
  rw [(socle D).card_eq_card_quotient_mul_card_subgroup, Nat.ordProj_mul 2 Nat.card_pos.ne' Nat.card_pos.ne',
    oddPart, Nat.ordCompl_mul]
  change ordProj[2] (Nat.card (D ⧸ socle D)) * ordProj[2] (Nat.card (socle D)) ≤
    (oddPart (Nat.card (D ⧸ socle D)) * oddPart (Nat.card (socle D))) ^ 2
  calc
    _ ≤ Nat.card (socle D) * ordProj[2] (Nat.card (socle D)) := Nat.mul_le_mul_right _ hu
    _ = ordProj[2] (Nat.card (socle D)) ^ 2 * oddPart (Nat.card (socle D)) := by
      conv_lhs => lhs; rw [← two_pow_mul_oddPart (Nat.card (socle D))]
      ring
    _ ≤ oddPart (Nat.card (socle D)) ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_right _ hs
    _ ≤ _ := Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (odd_oddPart Nat.card_pos.ne').pos) 2

end Erdos1160
