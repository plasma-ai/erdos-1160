module

public import Erdos1160.CentralPresentationCount
public import Mathlib.Data.ZMod.Basic
import all Erdos1160.OddExtensionFibers
import Erdos1160.CentralPrimeSubgroup
import Erdos1160.GroupExtensionKernelCount
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Reducing order two hundred forty-three to central extension fibers

A group of order two hundred forty-three has a central subgroup of order three.
Its quotient has order eighty-one, so a finite cover of those quotient groups
provides a sum of bounds for central extensions.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- The cyclic central kernel of order three. -/
abbrev CentralKernelThree := Multiplicative (ZMod 3)

/-- Change the chosen quotient of a central extension by an isomorphism. -/
theorem HasCentralExtension.changeQuotient {N Q Q' : Type} [Group N] [Group Q] [Group Q']
    {G : FiniteGrp.{0}} (h : HasCentralExtension N Q G) (e : Q ≃* Q') :
    HasCentralExtension N Q' G := by
  obtain ⟨S, hS⟩ := h
  exact ⟨Erdos1160.changeQuotient e S, hS⟩

/-- Every order-two-hundred-forty-three group is a central extension of a group of order eighty-one. -/
theorem exists_central_extension_order243 (G : FiniteGrp.{0}) (hG : Nat.card G = 243) :
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 81 ∧ HasCentralExtension CentralKernelThree Q G := by
  have hGp : Nat.card G = 3 ^ 5 := hG
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hdiv : 3 ∣ Nat.card (⊤ : Subgroup G) := by rw [Subgroup.card_top, hG]; decide
  obtain ⟨K, hK, hcentral, _⟩ :=
    exists_central_prime_le_normal (IsPGroup.of_card hGp) (⊤ : Subgroup G) hdiv
  let : K.Normal := Subgroup.normal_of_le_center hcentral
  let Q := FiniteGrp.of (G ⧸ K)
  have hQ : Nat.card Q = 81 := by
    have h := K.card_mul_index
    rw [hK, hG, K.index_eq_card] at h
    exact (by omega : Nat.card (G ⧸ K) = 81)
  let e : K ≃* CentralKernelThree := mulEquivOfPrimeCardEq hK (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  let E := extensionOfQuotient K (MulEquiv.refl (G ⧸ K))
  refine ⟨Q, hQ, changeKernel e.symm E, fun n g => ?_⟩
  exact (Subgroup.mem_center_iff.mp (hcentral (e.symm n).property) g).symm

/-- Sum the class counts of a finite cover at order two hundred forty-three. -/
theorem g_order243_le_sum_of_cover {I : Type} [Fintype I] (P : I → FiniteGrp.{0} → Prop)
    (hcover : ∀ E : FiniteGrp.{0}, Nat.card E = 243 → ∃ i, P i E) :
    g 243 ≤ ∑ i, gWith (P i) 243 := by
  have hg : g 243 = gWith (fun _ => True) 243 := by
    unfold g gWith
    congr 1
    ext c
    constructor
    · rintro ⟨G, hG, rfl⟩
      exact ⟨G, ⟨hG, trivial⟩, rfl⟩
    · rintro ⟨G, ⟨hG, _⟩, rfl⟩
      exact ⟨G, hG, rfl⟩
  rw [hg]
  exact gWith_le_sum_of_cover (fun _ => True) P 243 (fun E hE _ => hcover E hE)

end Erdos1160
