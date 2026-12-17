module

public import Erdos1160.Classes
public import Erdos1160.DihedralBinaryKernelCount
public import Erdos1160.SplitActionCount

/-! # Counting Sylow markings over a fixed quotient group -/

@[expose] public section

set_option autoImplicit false
open scoped BigOperators

namespace Erdos1160

/-- A finite group with one homomorphism from each prescribed group. The
maps may have kernels after projecting the original Sylows to a quotient. -/
structure GroupWithMarks (A : FiniteGrp.{0} → Prop) (d : ℕ)
    {I : Type*} (P : I → Type*) [∀ i, Group (P i)] where
  group : FiniteGrp.{0}
  card_eq : Nat.card group = d
  property : A group
  mark : ∀ i, P i →* group

/-- Marked isomorphisms commute with each of the prescribed homomorphisms. -/
def groupWithMarksSetoid (A : FiniteGrp.{0} → Prop) (d : ℕ)
    {I : Type*} (P : I → Type*) [∀ i, Group (P i)] : Setoid (GroupWithMarks A d P) where
  r G H := ∃ e : G.group ≃* H.group, ∀ i x, e (G.mark i x) = H.mark i x
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro G
      exact ⟨MulEquiv.refl _, fun _ _ => rfl⟩
    · rintro G H ⟨e, he⟩
      exact ⟨e.symm, fun i x => by rw [← he, MulEquiv.symm_apply_apply]⟩
    · rintro G H K ⟨e, he⟩ ⟨f, hf⟩
      exact ⟨e.trans f, fun i x => by rw [MulEquiv.trans_apply, he, hf]⟩

abbrev GroupWithMarksClass (A : FiniteGrp.{0} → Prop) (d : ℕ)
    {I : Type*} (P : I → Type*) [∀ i, Group (P i)] :=
  Quotient (groupWithMarksSetoid A d P)

private theorem sum_factorization_le_of_injective {I : Type*} [Fintype I] (n : ℕ)
    (prime : I → ℕ) (hprime : Function.Injective prime) :
    (∑ i : I, n.factorization (prime i)) ≤ n.primeFactorsList.length := by
  classical
  let S := Finset.univ.image prime
  have hsum : (∑ p ∈ n.primeFactors, n.factorization p) = n.primeFactorsList.length := by
    simpa only [Nat.toFinset_factors, Nat.primeFactorsList_count_eq] using
      (List.sum_toFinset_count_eq_length n.primeFactorsList)
  calc
    _ = ∑ p ∈ S, n.factorization p := (Finset.sum_image hprime.injOn).symm
    _ = ∑ p ∈ S ∩ n.primeFactors, n.factorization p := by
      apply (Finset.sum_subset Finset.inter_subset_left _).symm
      intro p hp hnot
      have hp' : p ∉ n.primeFactors := fun h => hnot (Finset.mem_inter.mpr ⟨hp, h⟩)
      exact Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using hp')
    _ ≤ ∑ p ∈ n.primeFactors, n.factorization p :=
      Finset.sum_le_sum_of_subset Finset.inter_subset_right
    _ = _ := hsum

/-- The maps from the prescribed Sylow groups are determined by the image
of each Sylow generator in the target. Indices of primes outside the order
carry trivial groups. -/
theorem card_terminal_sylow_markings_le_of_injective_index
    {I : Type*} [Fintype I] {n : ℕ} {P : I → Type*}
    [∀ i, Group (P i)] [∀ i, Finite (P i)] (Q : Type*) [Group Q] [Finite Q]
    (prime : I → ℕ) (hprime : Function.Injective prime) (hp : ∀ i, (prime i).Prime)
    (hP : ∀ i, Nat.card (P i) = (prime i) ^ n.factorization (prime i)) :
    Nat.card (∀ i : I, P i →* Q) ≤ Nat.card Q ^ n.primeFactorsList.length := by
  classical
  let (i : I) : Finite (P i →* Q) :=
    Finite.of_injective (fun f : P i →* Q => (f : P i → Q)) DFunLike.coe_injective
  calc
    Nat.card (∀ i : I, P i →* Q) = ∏ i : I, Nat.card (P i →* Q) := Nat.card_pi
    _ ≤ ∏ i : I, Nat.card Q ^ n.factorization (prime i) := by
      apply Finset.prod_le_prod
      intro i _
      have hrank := rank_le_of_card_prime_pow (P i) (hp i) (hP i)
      exact card_monoidHom_le_card_pow_rank.trans (Nat.pow_le_pow_right Nat.card_pos hrank)
    _ = Nat.card Q ^ (∑ i : I, n.factorization (prime i)) := Finset.prod_pow_eq_pow_sum ..
    _ ≤ _ := Nat.pow_le_pow_right Nat.card_pos (sum_factorization_le_of_injective n prime hprime)

/-- The maps from the prescribed Sylow groups are determined by the image
of each Sylow generator in the target. -/
theorem card_terminal_sylow_markings_le {n : ℕ} {P : n.primeFactors → Type*}
    [∀ p, Group (P p)] [∀ p, Finite (P p)] (Q : Type*) [Group Q] [Finite Q]
    (hP : ∀ p : n.primeFactors, Nat.card (P p) = (p : ℕ) ^ n.factorization p) :
    Nat.card (∀ p : n.primeFactors, P p →* Q) ≤ Nat.card Q ^ n.primeFactorsList.length :=
  card_terminal_sylow_markings_le_of_injective_index Q Subtype.val Subtype.val_injective
    (fun p => Nat.prime_of_mem_primeFactors p.property) hP

/-- Transporting marks to a representative of each group class enumerates
the marked isomorphism classes of terminal quotients. The index type can
include primes whose factorization exponent is zero. -/
theorem finite_and_card_groupWithMarksClass_le_of_injective_index
    {I : Type*} [Fintype I] {n d : ℕ} {P : I → Type*}
    [∀ i, Group (P i)] [∀ i, Finite (P i)] (A : FiniteGrp.{0} → Prop)
    (prime : I → ℕ) (hprime : Function.Injective prime) (hp : ∀ i, (prime i).Prime)
    (hP : ∀ i, Nat.card (P i) = (prime i) ^ n.factorization (prime i)) :
    Finite (GroupWithMarksClass A d P) ∧
      Nat.card (GroupWithMarksClass A d P) ≤ gWith A d * d ^ n.primeFactorsList.length := by
  classical
  let X := classesWith A d
  let Q (x : X) : FiniteGrp.{0} := x.property.choose
  have hQ (x : X) := x.property.choose_spec
  let Y (x : X) := ∀ i : I, P i →* Q x
  let : Finite X := classesWith_finite A d
  let : Fintype X := Fintype.ofFinite X
  let (x : X) (i : I) : Finite (P i →* Q x) :=
    Finite.of_injective (fun f : P i →* Q x => (f : P i → Q x)) DFunLike.coe_injective
  let model (y : Σ x : X, Y x) : GroupWithMarksClass A d P :=
    Quotient.mk _ ⟨Q y.1, (hQ y.1).1.1, (hQ y.1).1.2, y.2⟩
  have hcover : Function.Surjective model := by
    intro z
    induction z using Quotient.inductionOn with
    | _ M =>
      let x : X := ⟨cls M.group, M.group, ⟨M.card_eq, M.property⟩, rfl⟩
      obtain ⟨e⟩ := (cls_eq_iff (Q x) M.group).mp (hQ x).2
      refine ⟨⟨x, fun i => e.symm.toMonoidHom.comp (M.mark i)⟩, Quotient.sound ?_⟩
      exact ⟨e, fun i u => e.apply_symm_apply (M.mark i u)⟩
  have hcount (x : X) : Nat.card (Y x) ≤ d ^ n.primeFactorsList.length := by
    calc
      _ ≤ Nat.card (Q x) ^ n.primeFactorsList.length :=
        card_terminal_sylow_markings_le_of_injective_index (Q x) prime hprime hp hP
      _ = _ := congrArg (fun a => a ^ n.primeFactorsList.length) (hQ x).1.1
  refine ⟨Finite.of_surjective model hcover, ?_⟩
  calc
    _ ≤ Nat.card (Σ x : X, Y x) := Nat.card_le_card_of_surjective model hcover
    _ = ∑ x : X, Nat.card (Y x) := Nat.card_sigma
    _ ≤ ∑ _ : X, d ^ n.primeFactorsList.length := Finset.sum_le_sum fun x _ => hcount x
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]
      rfl

/-- The terminal count with marks running over the primes of the order. -/
theorem finite_and_card_groupWithMarksClass_le {n d : ℕ} {P : n.primeFactors → Type*}
    [∀ p, Group (P p)] [∀ p, Finite (P p)] (A : FiniteGrp.{0} → Prop)
    (hP : ∀ p : n.primeFactors, Nat.card (P p) = (p : ℕ) ^ n.factorization p) :
    Finite (GroupWithMarksClass A d P) ∧
      Nat.card (GroupWithMarksClass A d P) ≤ gWith A d * d ^ n.primeFactorsList.length :=
  finite_and_card_groupWithMarksClass_le_of_injective_index A Subtype.val Subtype.val_injective
    (fun p => Nat.prime_of_mem_primeFactors p.property) hP

end Erdos1160

/-- info: 'Erdos1160.finite_and_card_groupWithMarksClass_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finite_and_card_groupWithMarksClass_le

/-- info: 'Erdos1160.finite_and_card_groupWithMarksClass_le_of_injective_index' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finite_and_card_groupWithMarksClass_le_of_injective_index
