module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Alternating.KleinFour
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Splitting from the lifted Klein four normalizer

The lift of the Klein four subgroup has normalizer covering the quotient
with the kernel. A trivial kernel intersection gives a complement, while
centralization by the whole kernel makes the lift normal.
-/

@[expose] public section

set_option autoImplicit false

open scoped Pointwise

namespace Erdos1160

/-- If the lifted Klein four has trivial centralizer in the kernel, its
normalizer complements the kernel and realizes the alternating quotient. -/
theorem split_alternating_four_extension_of_disjoint_centralizer {G : Type*} [Group G]
    (f : G →* alternatingGroup (Fin 4)) (hf : Function.Surjective f) (Q : Subgroup G)
    (hSup : f.ker ⊔ Subgroup.normalizer (Q : Set G) = ⊤)
    (hInter : f.ker ⊓ Subgroup.normalizer (Q : Set G) =
      f.ker ⊓ Subgroup.centralizer (Q : Set G))
    (hDisjoint : Disjoint f.ker (Subgroup.centralizer (Q : Set G))) :
    ∃ φ : alternatingGroup (Fin 4) →* MulAut f.ker,
      Nonempty (G ≃* f.ker ⋊[φ] alternatingGroup (Fin 4)) := by
  let N := Subgroup.normalizer (Q : Set G)
  have hDisjointN : Disjoint f.ker N := by
    rw [disjoint_iff_inf_le, show f.ker ⊓ N = _ from hInter]
    exact disjoint_iff_inf_le.mp hDisjoint
  have hComp : f.ker.IsComplement' N := Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    hDisjointN (by rw [← Subgroup.normal_mul, show f.ker ⊔ N = ⊤ from hSup, Subgroup.coe_top])
  let eN := hComp.symm.QuotientMulEquiv.symm.trans (QuotientGroup.quotientKerEquivOfSurjective f hf)
  exact ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hComp).symm.trans
    (SemidirectProduct.congr' (MulEquiv.refl f.ker) eN)⟩⟩

/-- If the kernel centralizes the lift of the Klein four, the lift is a
normal Klein four subgroup of the full group. -/
theorem normal_klein_of_alternating_four_kernel_le_centralizer {G : Type*} [Group G]
    (f : G →* alternatingGroup (Fin 4)) (Q : Subgroup G)
    (hMap : Q.map f = alternatingGroup.kleinFour (Fin 4)) (hDisjoint : Disjoint f.ker Q)
    (hSup : f.ker ⊔ Subgroup.normalizer (Q : Set G) = ⊤)
    (hCentral : f.ker ≤ Subgroup.centralizer (Q : Set G)) :
    Q.Normal ∧ Nonempty (Q ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  have hLe := hCentral.trans (Subgroup.centralizer_le_normalizer (Q : Set G))
  have hTop : Subgroup.normalizer (Q : Set G) = ⊤ := (sup_of_le_right hLe).symm.trans hSup
  have hInjective : Function.Injective (f.domRestrict Q) := by
    rw [← MonoidHom.ker_eq_bot_iff _, MonoidHom.ker_domRestrict, Subgroup.subgroupOf_eq_bot]
    exact hDisjoint
  let L := alternatingGroup.kleinFour (Fin 4)
  have hRange : (f.domRestrict Q).range = L := by
    rw [MonoidHom.domRestrict_range]
    exact hMap
  let e := (MonoidHom.ofInjective hInjective).trans (MulEquiv.subgroupCongr hRange)
  let : IsKleinFour L := alternatingGroup.kleinFour_isKleinFour (by simp)
  obtain ⟨u⟩ := IsKleinFour.nonempty_mulEquiv (G₁ := L) (G₂ := Multiplicative (ZMod 2 × ZMod 2))
  exact ⟨Subgroup.normalizer_eq_top_iff.mp hTop, ⟨e.trans u⟩⟩

/-- info: 'Erdos1160.split_alternating_four_extension_of_disjoint_centralizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms split_alternating_four_extension_of_disjoint_centralizer

/-- info: 'Erdos1160.normal_klein_of_alternating_four_kernel_le_centralizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms normal_klein_of_alternating_four_kernel_le_centralizer

end Erdos1160
