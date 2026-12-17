module

public import Erdos1160.OrderedPairTorusRestriction
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
import Mathlib.Data.Fin.Tuple.Embedding

/-!
# The restricted action at zero and infinity
-/

@[expose] public section

open Equiv MulAction Subgroup
open scoped OnePoint

namespace Erdos1160

variable {F : Type*} [Field F]

private def markedPair (F : Type*) [Field F] : Fin 2 ↪ OnePoint F :=
  Function.Embedding.embFinTwo (OnePoint.coe_ne_infty (0 : F)).symm

private theorem mem_markedPair {x : OnePoint F} :
    x ∈ Set.range (markedPair F) ↔ x = ∞ ∨ x = ((0 : F) : OnePoint F) := by
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> first | exact Or.inl rfl | exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

variable (A : Type*) [Group A] [MulAction A (OnePoint F)]

private def unitPoint (u : Fˣ) : SubMulAction.ofFixingSubgroup A (Set.range (markedPair F)) :=
  ⟨((u : F) : OnePoint F), fun h => by
    rcases mem_markedPair.mp h with h | h
    · exact OnePoint.coe_ne_infty _ h
    · exact u.ne_zero (OnePoint.coe_injective h)⟩

private noncomputable def unitsChart :
    SubMulAction.ofFixingSubgroup A (Set.range (markedPair F)) ≃ Fˣ := by
  refine (Equiv.ofBijective (unitPoint A) ⟨?_, ?_⟩).symm
  · exact fun a b h => Units.ext (OnePoint.coe_injective (congrArg Subtype.val h))
  · rintro ⟨y, hy⟩
    have h : y ≠ ∞ := fun hc => hy (mem_markedPair.mpr (Or.inl hc))
    obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.mp h
    have hx : x ≠ 0 := fun h => hy (mem_markedPair.mpr (Or.inr (congrArg OnePoint.some h)))
    exact ⟨Units.mk0 x hx, Subtype.ext rfl⟩

/-- An inner stabilizer acting by precisely the square scalars gives the
normalizer estimate in the natural permutation action on the field units. -/
theorem mul_card_outer_le_of_square_affine_action {G : Type*} [Group G] [Finite G]
    [Finite F] [MulAction (MulAut G) (OnePoint F)] [FaithfulSMul (MulAut G) (OnePoint F)]
    (t : Fˣ) (ht : Function.Surjective (fun j : ℤ => t ^ j)) {m : ℕ}
    (hsize : m * (Nat.card (OnePoint F) * (Nat.card (OnePoint F) - 1)) ≤ Nat.card G)
    (hconj : Function.Injective (MulAut.conj (G := G)))
    (hfix : ∀ g : G, MulAut.conj g • (∞ : OnePoint F) = ∞ →
      MulAut.conj g • ((0 : F) : OnePoint F) = (0 : F) →
      ∃ b : Fˣ, ∀ x : F, MulAut.conj g • (x : OnePoint F) = (((b : F) ^ 2 * x : F) : OnePoint F))
    (hdiag : ∃ g : G, MulAut.conj g • (∞ : OnePoint F) = ∞ ∧
      ∀ x : F, MulAut.conj g • (x : OnePoint F) = (((t : F) ^ 2 * x : F) : OnePoint F)) :
    m * Nat.card (OuterAutomorphismGroup G) ≤
      Nat.card (normalizer (zpowers (toPermHom Fˣ Fˣ (t ^ 2)) : Set (Perm Fˣ))) := by
  classical
  let : Fintype F := Fintype.ofFinite F
  let D := Set.range (markedPair F)
  let H := fixingSubgroup (MulAut G) D
  let Y := SubMulAction.ofFixingSubgroup (MulAut G) D
  let E := unitsChart (F := F) (MulAut G)
  let f := E.permCongrHom.toMonoidHom.comp (toPermHom H Y)
  let z := toPermHom Fˣ Fˣ
  have hpoint (a : H) (u : Fˣ) :
      (((f a u : Fˣ) : F) : OnePoint F) = (a : MulAut G) • (((u : F) : OnePoint F)) := by
    have h : E.symm (f a u) = a • E.symm u := E.symm_apply_apply _
    exact congrArg Subtype.val h
  have hscalar (a : H) (b : Fˣ)
      (h : ∀ x : F, (a : MulAut G) • (x : OnePoint F) = (((b : F) ^ 2 * x : F) : OnePoint F)) :
      f a = z (b ^ 2) := by
    apply Equiv.ext
    intro u
    apply Units.ext
    apply OnePoint.coe_injective
    exact (hpoint a u).trans (h (u : F))
  apply mul_card_outer_le_of_restricted_inner_torus (markedPair F) E _ hsize hconj
  change ((MulAut.conj (G := G)).range.subgroupOf H).map f = zpowers (z (t ^ 2))
  apply le_antisymm
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨g, hg⟩ := ha
    have h := (mem_fixingSubgroup_iff (MulAut G)).mp a.property
    obtain ⟨b, hb⟩ := hfix g (by rw [hg]; exact h _ (mem_markedPair.mpr (Or.inl rfl)))
      (by rw [hg]; exact h _ (mem_markedPair.mpr (Or.inr rfl)))
    obtain ⟨j, rfl⟩ := ht b
    refine ⟨j, ?_⟩
    change (z (t ^ 2)) ^ j = f a
    rw [← map_zpow, hscalar a _ (hg ▸ hb)]
    exact congrArg z (by simpa using zpow_comm t 2 j)
  · apply zpowers_le.mpr
    obtain ⟨g, hi, hg⟩ := hdiag
    have ha : MulAut.conj g ∈ H := by
      apply (mem_fixingSubgroup_iff (MulAut G)).mpr
      intro x hx
      rcases mem_markedPair.mp hx with rfl | rfl
      · exact hi
      · simpa using hg 0
    let a : H := ⟨MulAut.conj g, ha⟩
    exact ⟨a, ⟨g, rfl⟩, hscalar a t hg⟩

end Erdos1160
