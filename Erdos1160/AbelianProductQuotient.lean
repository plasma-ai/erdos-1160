module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# A presentation for a finite product of cyclic factors

The relators consist of one power for each generator and one commutator for
each distinct pair. The proof also applies to a factor of order zero, where
the power relation is vacuous and the cyclic factor is infinite.
-/

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- One index for each distinct pair of generators. -/
abbrev AbelianProductPair (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

/-- A product with the cyclic factor of order `m i` in coordinate `i`. -/
abbrev AbelianProduct {d : ℕ} (m : Fin d → ℕ) :=
  (i : Fin d) → Multiplicative (ZMod (m i))

/-- The generator of one cyclic coordinate in the product. -/
def abelianProductGenerator {d : ℕ} (m : Fin d → ℕ) (i : Fin d) : AbelianProduct m :=
  Pi.mulSingle i (Multiplicative.ofAdd 1)

/-- The presentation map from the free group to the cyclic product. -/
def abelianProductProjection {d : ℕ} (m : Fin d → ℕ) : FreeGroup (Fin d) →* AbelianProduct m :=
  FreeGroup.lift (abelianProductGenerator m)

/-- The power and commutator relators of the cyclic product. -/
def abelianProductRelator {d : ℕ} (m : Fin d → ℕ) :
    Fin d ⊕ AbelianProductPair d → FreeGroup (Fin d)
  | .inl i => FreeGroup.of i ^ m i
  | .inr p => ⁅FreeGroup.of p.1.1, FreeGroup.of p.1.2⁆

private theorem cyclicGenerator_pow (m : ℕ) :
    (Multiplicative.ofAdd (1 : ZMod m)) ^ m = 1 := by
  apply Multiplicative.toAdd.injective
  change m • (1 : ZMod m) = 0
  rw [nsmul_one, ZMod.natCast_self]

/-- The individual cyclic generators generate the entire product. -/
theorem abelianProductProjection_surjective {d : ℕ} (m : Fin d → ℕ) :
    Function.Surjective (abelianProductProjection m) := by
  apply FreeGroup.lift_surjective_iff_closure_range_eq_top.mpr
  apply top_unique
  intro v _
  refine Pi.mulSingle_induction (fun t => t ∈ closure (Set.range (abelianProductGenerator m)))
    v (one_mem _) (fun _ _ => mul_mem) ?_
  intro i x
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective x.toAdd
  have hx : (Multiplicative.ofAdd (1 : ZMod (m i))) ^ k = x := by
    apply Multiplicative.toAdd.injective
    change k • (1 : ZMod (m i)) = x.toAdd
    simpa only [zsmul_one] using hk
  change MonoidHom.mulSingle (fun j => Multiplicative (ZMod (m j))) i x ∈ _
  rw [← hx, map_zpow]
  have hi : abelianProductGenerator m i ∈ closure (Set.range (abelianProductGenerator m)) :=
    subset_closure ⟨i, rfl⟩
  exact zpow_mem hi k

/-- The power and pair commutator relators generate the kernel as a normal subgroup. -/
theorem abelianProduct_normalClosure_relators {d : ℕ} (m : Fin d → ℕ) :
    normalClosure (Set.range (abelianProductRelator m)) = (abelianProductProjection m).ker := by
  let F := FreeGroup (Fin d)
  let R := normalClosure (Set.range (abelianProductRelator m))
  let p := QuotientGroup.mk' R
  let Q := F ⧸ R
  have hR : R ≤ (abelianProductProjection m).ker := by
    apply normalClosure_le_normal
    rintro _ ⟨i | ij, rfl⟩
    · change (abelianProductProjection m) (FreeGroup.of i ^ m i) = 1
      rw [map_pow, abelianProductProjection, FreeGroup.lift_apply_of]
      change (MonoidHom.mulSingle (fun j => Multiplicative (ZMod (m j))) i
        (Multiplicative.ofAdd 1)) ^ (m i) = 1
      rw [← map_pow, cyclicGenerator_pow, map_one]
    · change (abelianProductProjection m) ⁅FreeGroup.of ij.1.1, FreeGroup.of ij.1.2⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact mul_comm _ _
  have hpair (i j : Fin d) : Commute (p (FreeGroup.of i)) (p (FreeGroup.of j)) := by
    have hlt (a b : Fin d) (hab : a < b) : Commute (p (FreeGroup.of a)) (p (FreeGroup.of b)) := by
      apply commutatorElement_eq_one_iff_commute.mp
      rw [← map_commutatorElement]
      change ⁅FreeGroup.of a, FreeGroup.of b⁆ ∈ p.ker
      rw [show p.ker = R from QuotientGroup.ker_mk' R]
      exact subset_normalClosure ⟨Sum.inr ⟨(a, b), hab⟩, rfl⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact hlt i j hij
    · exact Commute.refl _
    · exact (hlt j i hji).symm
  let T := closure (Set.range (p ∘ (FreeGroup.of : Fin d → F)))
  have hT : T = ⊤ := by
    change closure (Set.range (p ∘ (FreeGroup.of : Fin d → F))) = ⊤
    rw [Set.range_comp, ← MonoidHom.map_closure, FreeGroup.closure_range_of,
      map_top_of_surjective p (QuotientGroup.mk'_surjective R)]
  let _ : IsMulCommutative T := isMulCommutative_closure (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _
    exact hpair i j)
  let : CommGroup Q :=
    { (inferInstance : Group Q) with
      mul_comm := fun a b => setLike_mul_comm (s := T) (hT.symm ▸ mem_top a) (hT.symm ▸ mem_top b) }
  have hpower (i : Fin d) : p (FreeGroup.of i) ^ m i = 1 := by
    rw [← map_pow]
    change FreeGroup.of i ^ m i ∈ p.ker
    rw [show p.ker = R from QuotientGroup.ker_mk' R]
    exact subset_normalClosure ⟨Sum.inl i, rfl⟩
  let aHom (i : Fin d) : ℤ →+ Additive Q :=
    { toFun := fun n => Additive.ofMul (p (FreeGroup.of i) ^ n)
      map_zero' := by simp
      map_add' := by intro a b; exact congrArg Additive.ofMul (zpow_add _ _ _) }
  let f (i : Fin d) : {f : ℤ →+ Additive Q // f (m i) = 0} :=
    ⟨aHom i, by
      change Additive.ofMul (p (FreeGroup.of i) ^ (m i : ℤ)) = 0
      rw [zpow_natCast, hpower]
      rfl⟩
  let g (i : Fin d) : Multiplicative (ZMod (m i)) →* Q :=
    (ZMod.lift (m i) (f i)).toMultiplicativeLeft
  let E := Pi.monoidHomMulEquiv (fun j => Multiplicative (ZMod (m j))) Q
  let s : AbelianProduct m →* Q := E.symm g
  have hs (i : Fin d) : s (abelianProductGenerator m i) = p (FreeGroup.of i) := by
    have hc := congrArg (fun h : (j : Fin d) → Multiplicative (ZMod (m j)) →* Q =>
      h i (Multiplicative.ofAdd 1)) (E.apply_symm_apply g)
    change s (abelianProductGenerator m i) = g i (Multiplicative.ofAdd 1) at hc
    rw [hc]
    change (ZMod.lift (m i) (f i) (1 : ZMod (m i))).toMul = _
    rw [show (1 : ZMod (m i)) = ((1 : ℤ) : ZMod (m i)) by simp, ZMod.lift_coe]
    change p (FreeGroup.of i) ^ (1 : ℤ) = _
    rw [zpow_one]
  have hcomp : s.comp (abelianProductProjection m) = p :=
    FreeGroup.ext_hom _ _ fun i => by
      change s (FreeGroup.lift (abelianProductGenerator m) (FreeGroup.of i)) = _
      rw [FreeGroup.lift_apply_of, hs]
  refine le_antisymm hR ?_
  change (abelianProductProjection m).ker ≤ R
  rw [← show p.ker = R from QuotientGroup.ker_mk' R, ← hcomp]
  intro x hx
  change (abelianProductProjection m) x = 1 at hx
  change s ((abelianProductProjection m) x) = 1
  rw [hx, map_one]

end Erdos1160

/-- info: 'Erdos1160.abelianProduct_normalClosure_relators' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.abelianProduct_normalClosure_relators
