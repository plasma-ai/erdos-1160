module

public import Erdos1160.ElementaryIrreducibleExtensionCount

import Erdos1160.NormalPrime

/-!
# Extension counts for chief factors of order two and three

The automorphism group of the order-two kernel is trivial. For the
order-three kernel the action is determined by restriction to a Sylow two
subgroup of the quotient. The relator count is the same in both cases.
-/

@[expose] public section

namespace Erdos1160

private theorem card_cyclic_prime_aut (p : ℕ) [Fact p.Prime] : Nat.card (MulAut (CyclicPrime p)) = p - 1 := by
  have hp : Nat.card (CyclicPrime p) = p := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let : IsCyclic (CyclicPrime p) := isCyclic_of_prime_card hp
  rw [IsCyclic.card_mulAut, hp, Nat.totient_prime (Fact.out : p.Prime)]

private theorem card_actions_on_cyclic_two_le [Fact (Nat.Prime 2)] (Q : Type) [Group Q] [Finite Q] :
    Nat.card (Q →* MulAut (CyclicPrime 2)) ≤ 1 := by
  let M := MulAut (CyclicPrime 2)
  have hM : Nat.card M = 1 := card_cyclic_prime_aut 2
  let : Finite M := Finite.of_injective
    (fun f : M => (f : CyclicPrime 2 → CyclicPrime 2)) DFunLike.coe_injective
  let : Subsingleton M := Finite.card_le_one_iff_subsingleton.mp hM.le
  let : Finite (Q →* M) :=
    Finite.of_injective (fun f : Q →* M => (f : Q → M)) DFunLike.coe_injective
  apply Finite.card_le_one_iff_subsingleton.mpr
  exact ⟨fun f g => MonoidHom.ext fun x => Subsingleton.elim (f x) (g x)⟩

private theorem card_actions_on_cyclic_three_le [Fact (Nat.Prime 3)] (Q : Type) [Group Q] [Finite Q] :
    Nat.card (Q →* MulAut (CyclicPrime 3)) ≤ 2 ^ (Nat.card Q).factorization 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let M := MulAut (CyclicPrime 3)
  have hM : Nat.card M = 2 := card_cyclic_prime_aut 3
  let : IsCyclic M := isCyclic_of_prime_card hM
  let : CommGroup M := IsCyclic.commGroup
  let P : Sylow 2 Q := default
  let res (φ : Q →* M) := φ.comp (P : Subgroup Q).subtype
  have hres : Function.Injective res := by
    intro f g hfg
    let δ := f / g
    have hP : (P : Subgroup Q) ≤ δ.ker := by
      intro x hx
      change f x / g x = 1
      exact div_eq_one.mpr (DFunLike.congr_fun hfg (⟨x, hx⟩ : P))
    have hindex : Nat.card δ.range ∣ P.index := by
      rw [← Subgroup.index_ker δ]
      exact Subgroup.index_dvd_of_le hP
    have hcard : Nat.card δ.range ∣ 2 := by
      rw [← hM]
      exact δ.range.card_subgroup_dvd_card
    have hone := Nat.eq_one_of_dvd_coprimes
      (Nat.prime_two.coprime_iff_not_dvd.mpr P.not_dvd_index) hcard hindex
    have hbot := δ.range.eq_bot_of_card_eq hone
    apply MonoidHom.ext
    intro x
    have hx : δ x ∈ δ.range := ⟨x, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hx
    exact div_eq_one.mp hx
  let : Finite M := Finite.of_injective
    (fun f : M => (f : CyclicPrime 3 → CyclicPrime 3)) DFunLike.coe_injective
  let : Finite (P →* M) :=
    Finite.of_injective (fun f : P →* M => (f : P → M)) DFunLike.coe_injective
  exact (Nat.card_le_card_of_injective res hres).trans
    ((card_actions_on_prime_le 3 P).trans_eq P.card_eq_multiplicity)

private theorem gWith_elementary_rank_one_le_of_action_count
    (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [Finite Q] {B : ℕ}
    (hB : Nat.card (Q →* MulAut (CyclicPrime p)) ≤ B) :
    gWith (fun E => ∃ S : GroupExtension (ElementaryAbelianCoordinates p 1) E Q,
      (elementaryCoordinateRepresentation p 1 S.quotientAction).IsIrreducible) (p * Nat.card Q) ≤
      B * p ^ ((Nat.card Q).factorization p + 1).choose 2 := by
  let N := ElementaryAbelianCoordinates p 1
  let e : N ≃* CyclicPrime p := AddEquiv.toMultiplicative (AddEquiv.funUnique (Fin 1) (ZMod p))
  let D (φ : Q →* MulAut N) := (elementaryCoordinateRepresentation p 1 φ).IsIrreducible
  let A : Set (Q →* MulAut N) := Set.univ
  have hA : Nat.card A ≤ B := calc
    _ = Nat.card (Q →* MulAut N) := Nat.card_congr (Equiv.Set.univ _)
    _ = Nat.card (Q →* MulAut (CyclicPrime p)) :=
      Nat.card_congr (MulAut.congr e).monoidHomCongrRightEquiv
    _ ≤ _ := hB
  let P : Sylow p Q := default
  have hN : Nat.card N = p := by
    rw [Nat.card_congr e.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcop : (Nat.card N).Coprime P.index := by
    rw [hN]
    exact (Fact.out : p.Prime).coprime_iff_not_dvd.mpr P.not_dvd_index
  have h := gWith_abelian_extension_le_of_action_cover_of_predicate N Q P.toSubgroup
    P.card_eq_multiplicity hcop D A (fun _ _ _ => ⟨1, Set.mem_univ _⟩)
  rw [hN] at h
  exact h.trans (Nat.mul_le_mul_right _ hA)

/-- The chief factor of order two has one action on its fixed coordinate kernel. -/
theorem gWith_elementary_two_extension_le_of_irreducible_action
    [Fact (Nat.Prime 2)] (Q : Type) [Group Q] [Finite Q] :
    gWith (fun E => ∃ S : GroupExtension (ElementaryAbelianCoordinates 2 1) E Q,
      (elementaryCoordinateRepresentation 2 1 S.quotientAction).IsIrreducible) (2 * Nat.card Q) ≤
      2 ^ ((Nat.card Q).factorization 2 + 1).choose 2 := by
  simpa only [one_mul] using gWith_elementary_rank_one_le_of_action_count 2 Q (card_actions_on_cyclic_two_le Q)

/-- Actions on the chief factor of order three number at most the order of a
Sylow two subgroup of the quotient. -/
theorem gWith_elementary_three_extension_le_of_irreducible_action
    [Fact (Nat.Prime 3)] (Q : Type) [Group Q] [Finite Q] :
    gWith (fun E => ∃ S : GroupExtension (ElementaryAbelianCoordinates 3 1) E Q,
      (elementaryCoordinateRepresentation 3 1 S.quotientAction).IsIrreducible) (3 * Nat.card Q) ≤
      2 ^ (Nat.card Q).factorization 2 * 3 ^ ((Nat.card Q).factorization 3 + 1).choose 2 :=
  gWith_elementary_rank_one_le_of_action_count 3 Q (card_actions_on_cyclic_three_le Q)

end Erdos1160

/-- info: 'Erdos1160.gWith_elementary_two_extension_le_of_irreducible_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_elementary_two_extension_le_of_irreducible_action

/-- info: 'Erdos1160.gWith_elementary_three_extension_le_of_irreducible_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_elementary_three_extension_le_of_irreducible_action
