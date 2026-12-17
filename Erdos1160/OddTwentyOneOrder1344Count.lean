module

public import Erdos1160.GeneratorTupleQuotientCover
public import Erdos1160.OddTwentyOneActionCover
public import Erdos1160.OddTwentyOneOrder1344Generation
public import Erdos1160.RestrictedQuotientExtensionCount

import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.SolvableOddCoreQuotient
import Mathlib.Tactic.Ring

/-!
# Counting binary extensions of the order-1344 quotient
-/

@[expose] public section

namespace Erdos1160

open Equiv

local instance oddTwentyOneOrder1344CountPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance oddTwentyOneOrder1344CountPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- A quotient of odd part twenty-one with trivial binary core embeds
in the permutation group on the twenty-one Sylow two cosets. -/
theorem exists_injective_perm_twenty_one_of_trivial_binary_core
    {Q : Type*} [Group Q] [Finite Q] {u : ℕ} (hQ : Nat.card Q = 2 ^ u * 21)
    (hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥) :
    ∃ f : Q →* Perm (Fin 21), Function.Injective f := by
  let P : Sylow 2 Q := Classical.choice inferInstance
  have hidx := (sylow_card_index_of_card_eq_prime_pow_mul P hQ (by decide)).2
  have hbot : P.normalCore = ⊥ :=
    hcore _ inferInstance (P.isPGroup'.to_le P.normalCore_le)
  let a := MulAction.toPermHom Q (Q ⧸ (P : Subgroup Q))
  have ha : Function.Injective a := (MonoidHom.ker_eq_bot_iff a).mp
    ((P : Subgroup Q).normalCore_eq_ker.symm.trans hbot)
  let e := (Finite.equivFin (Q ⧸ (P : Subgroup Q))).trans (finCongr (P.index_eq_card.symm.trans hidx))
  exact ⟨e.permCongrHom.toMonoidHom.comp a, e.permCongrHom.injective.comp ha⟩

/-- The normalizer and a list of (d) further generators cover the
quotient. The binary core is trivial. -/
def OddTwentyOneOrder1344Quotient (d : ℕ) (Q : FiniteGrp.{0}) : Prop :=
  Nat.card (Sylow 7 Q) = 64 ∧
    (∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥) ∧
    ∃ (P : Sylow 7 Q) (q : Fin d → Q),
      Subgroup.closure ((Subgroup.normalizer (P : Set Q) : Set Q) ∪ Set.range q) = ⊤

/-- A binary extension of an order-1344 quotient of the indicated type. -/
def OddTwentyOneOrder1344Family (r d : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 1344 ∧ OddTwentyOneOrder1344Quotient d Q ∧
    ExtensionOfKernelOrder (2 ^ r) Q E

private theorem exists_hall_generators_for_order1344
    {Q : Type} [Group Q] [Finite Q] {d : ℕ} (hQ : Nat.card Q = 1344)
    (h64 : Nat.card (Sylow 7 Q) = 64) (P : Sylow 7 Q) (q : Fin d → Q)
    (hgen : Subgroup.closure ((Subgroup.normalizer (P : Set Q) : Set Q) ∪ Set.range q) = ⊤) :
    ∃ Z : Finset (Subgroup.normalizer (P : Set Q)), Z.card ≤ 2 ∧
      Subgroup.closure (Z : Set (Subgroup.normalizer (P : Set Q))) = ⊤ ∧
      Subgroup.closure (Set.range (Sum.elim ((Subgroup.normalizer (P : Set Q)).subtype ∘
        (Subtype.val : Z → Subgroup.normalizer (P : Set Q))) q)) = ⊤ := by
  classical
  let H := Subgroup.normalizer (P : Set Q)
  obtain ⟨Z, hZcard, hz⟩ := Group.rank_spec H
  let z : Z → H := Subtype.val
  have hhall : Subgroup.closure (Set.range (H.subtype ∘ z)) = H := by
    rw [Set.range_comp, Subtype.range_val, ← MonoidHom.map_closure, hz, Subgroup.map_top,
      Subgroup.range_subtype]
  have hset : Set.range (Sum.elim (H.subtype ∘ z) q) =
      Set.range (H.subtype ∘ z) ∪ Set.range q := by
    ext x
    constructor
    · rintro ⟨(j | i), rfl⟩
      · exact Or.inl ⟨j, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    · rintro (⟨j, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Sum.inl j, rfl⟩
      · exact ⟨Sum.inr i, rfl⟩
  refine ⟨Z, hZcard.trans_le (rank_le_two_of_card_twenty_one
    (card_normalizer_seven_of_card_1344 hQ h64 P)), hz, ?_⟩
  change Subgroup.closure (Set.range (Sum.elim (H.subtype ∘ z) q)) = ⊤
  rw [hset, Subgroup.closure_union, hhall]
  simpa only [H, Subgroup.closure_union, Subgroup.closure_eq] using hgen

private theorem gWith_odd_twenty_one_order1344_fixed_quotient_le
    (r d : ℕ) (Q : FiniteGrp.{0}) (hQ : Nat.card Q = 1344)
    (hQtype : OddTwentyOneOrder1344Quotient d Q) :
    gWith (ExtensionOfKernelOrder (2 ^ r) Q) (2 ^ r * 1344) ≤
      g (2 ^ r) * 2 ^ (d * (r * r) + (4 + 64 * (2 + d)) * r + 3) := by
  classical
  rw [← hQ]
  apply gWith_by_kernel_le (fun N E => Nonempty (_root_.GroupExtension N E Q))
  · rintro N N' E e ⟨S⟩
    exact ⟨changeKernel e S⟩
  · intro N hN
    obtain ⟨h64, _, P, q, hgen⟩ := hQtype
    let H := Subgroup.normalizer (P : Set Q)
    have hidx : H.index = 64 := P.card_eq_index_normalizer.symm.trans h64
    have hH : Nat.card H = 21 := card_normalizer_seven_of_card_1344 hQ h64 P
    obtain ⟨Z, hZ, hz, hq⟩ := exists_hall_generators_for_order1344 hQ h64 P q hgen
    let z : Z → H := Subtype.val
    have hz' : Subgroup.closure (Set.range z) = ⊤ := by
      rw [show Set.range z = (Z : Set H) from Subtype.range_val, hz]
    have hcop : (Nat.card N).Coprime (Nat.card H) := by
      rw [hN, hH]
      exact (by decide : Nat.Coprime 2 21).pow_left r
    have hZ' : Nat.card Z ≤ 2 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      exact hZ
    obtain ⟨A, hA, hcover⟩ := exists_odd_twenty_one_action_range_predicate hN hH
    have hchart := gWith_extension_relativeHall_le_of_coprime_and_actions N Q Z (Fin d) H z q hz' hq
      hcop (fun f => A f.range) hcover
    have hAut := card_mulAut_le_of_card_two_pow N hN
    rw [hN, hidx, Nat.card_fin] at hchart
    calc
      _ ≤ _ := hchart
      _ ≤ 2 ^ (4 * r + 3) * ((2 ^ r) ^ r) ^ d * (2 ^ r) ^ (64 * (2 + d)) := by
        refine Nat.mul_le_mul (Nat.mul_le_mul hA (Nat.pow_le_pow_left hAut _)) ?_
        apply Nat.pow_le_pow_right (Nat.two_pow_pos r)
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_right hZ' _)
      _ = _ := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        ring

/-- An order-1344 quotient generated by its odd normalizer and (d)
additional elements admits a uniform relative chart for binary extensions. -/
theorem gWith_odd_twenty_one_order1344_family_le (r d : ℕ) :
    gWith (OddTwentyOneOrder1344Family r d) (2 ^ r * 1344) ≤
      g (2 ^ r) * 2 ^ (d * (r * r) + (4 + 64 * (2 + d)) * r + (3 + 66 * (2 + d))) := by
  classical
  have hcover := gWith_extensionOfKernelOrder_by_restricted_quotient_le
    (OddTwentyOneOrder1344Quotient d) (2 ^ r) 1344 _
    (gWith_odd_twenty_one_order1344_fixed_quotient_le r d)
  have hsub : gWith (OddTwentyOneOrder1344Quotient d) 1344 ≤
      gWith (fun Q => (∃ f : Q →* Perm (Fin 21), Function.Injective f) ∧ Group.rank Q ≤ 2 + d) 1344 := by
    apply Set.ncard_le_ncard _ (classesWith_finite _ _)
    apply Set.image_mono
    rintro Q ⟨hQ, h64, hcore, P, q, hgen⟩
    refine ⟨hQ, exists_injective_perm_twenty_one_of_trivial_binary_core
      (u := 6) hQ hcore, ?_⟩
    obtain ⟨Z, hZ, _, hq⟩ := exists_hall_generators_for_order1344 hQ h64 P q hgen
    have h := rank_le_of_closure_range_eq_top _ hq
    rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Z), Fintype.card_coe, Nat.card_fin] at h
    exact h.trans (Nat.add_le_add_right hZ _)
  have hquot : gWith (OddTwentyOneOrder1344Quotient d) 1344 ≤ 2 ^ (66 * (2 + d)) := calc
    _ ≤ _ := hsub
    _ ≤ (21 : ℕ).factorial ^ (2 + d) := gWith_of_embeds_perm_rank_le 21 1344 (2 + d)
    _ ≤ (2 ^ 66) ^ (2 + d) := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [pow_mul]
  calc
    _ ≤ gWith (OddTwentyOneOrder1344Quotient d) 1344 *
        (g (2 ^ r) * 2 ^ (d * (r * r) + (4 + 64 * (2 + d)) * r + 3)) := hcover
    _ ≤ 2 ^ (66 * (2 + d)) * (g (2 ^ r) * 2 ^ (d * (r * r) + (4 + 64 * (2 + d)) * r + 3)) :=
      Nat.mul_le_mul_right _ hquot
    _ = _ := by rw [pow_add, pow_add]; ring

/-- A binary core quotient of order 1344 with sixty-four Sylow seven
subgroups is covered by the two-generator relative chart. -/
theorem oddTwentyOneOrder1344Family_two_of_sylow_core
    {E : FiniteGrp.{0}} (P : Sylow 2 E) {r : ℕ} (hker : Nat.card P.normalCore = 2 ^ r)
    (hQ : Nat.card (E ⧸ P.normalCore) = 1344)
    (h64 : Nat.card (Sylow 7 (E ⧸ P.normalCore)) = 64) :
    OddTwentyOneOrder1344Family r 2 E := by
  let Q := E ⧸ P.normalCore
  have hcore : ∀ N : Subgroup Q, N.Normal → IsPGroup 2 N → N = ⊥ :=
    fun N hN hP => @normal_pgroup_eq_bot_sylowCore_quotient E _ 2 _ P N hN hP
  let R : Sylow 7 Q := Classical.choice inferInstance
  let S : Sylow 2 Q := Classical.choice inferInstance
  obtain ⟨q, _, hq⟩ := exists_two_binary_generators_over_normalizer_of_card_1344 hQ h64 R S
  refine ⟨FiniteGrp.of Q, hQ, ⟨h64, hcore, R, q, hq⟩, ?_⟩
  exact hker ▸ extensionOfKernelOrder_of_quotient P.normalCore (MulEquiv.refl Q)

end Erdos1160

/-- info: 'Erdos1160.gWith_odd_twenty_one_order1344_family_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_odd_twenty_one_order1344_family_le

/-- info: 'Erdos1160.oddTwentyOneOrder1344Family_two_of_sylow_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.oddTwentyOneOrder1344Family_two_of_sylow_core
