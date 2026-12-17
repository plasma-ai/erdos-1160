module

public import Erdos1160.AbelianProductQuotient
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- Commuting generators with the given power relations give a quotient of the cyclic product. -/
theorem exists_surjective_abelianProduct_hom {G : Type*} [Group G] {d : ℕ}
    (m : Fin d → ℕ) (x : Fin d → G) (hgen : closure (Set.range x) = ⊤)
    (hpow : ∀ i, x i ^ m i = 1) (hcomm : ∀ i j, Commute (x i) (x j)) :
    ∃ f : AbelianProduct m →* G, Function.Surjective f ∧
      ∀ i, f (abelianProductGenerator m i) = x i := by
  let p := abelianProductProjection m
  let u := FreeGroup.lift x
  have hu : Function.Surjective u := FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr hgen
  have hu_gen (i : Fin d) : u (FreeGroup.of i) = x i := FreeGroup.lift_apply_of
  have hker : p.ker ≤ u.ker := by
    rw [← abelianProduct_normalClosure_relators m]
    apply normalClosure_le_normal
    rintro _ ⟨i | ij, rfl⟩
    · change u (FreeGroup.of i ^ m i) = 1
      rw [map_pow, hu_gen]
      exact hpow i
    · change u ⁅FreeGroup.of ij.1.1, FreeGroup.of ij.1.2⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute, hu_gen, hu_gen]
      exact hcomm ij.1.1 ij.1.2
  let e := QuotientGroup.quotientKerEquivOfSurjective (φ := p) (abelianProductProjection_surjective m)
  let v := QuotientGroup.lift p.ker u hker
  refine ⟨v.comp e.symm.toMonoidHom,
    (QuotientGroup.lift_surjective_of_surjective _ u hu hker).comp e.symm.surjective, ?_⟩
  intro i
  have hp_gen : p (FreeGroup.of i) = abelianProductGenerator m i := FreeGroup.lift_apply_of
  rw [← hp_gen]
  have he : e (QuotientGroup.mk (FreeGroup.of i)) = p (FreeGroup.of i) := rfl
  change v (e.symm (p (FreeGroup.of i))) = x i
  rw [← he, e.symm_apply_apply]
  exact hu_gen i

end Erdos1160

/-- info: 'Erdos1160.exists_surjective_abelianProduct_hom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_surjective_abelianProduct_hom
