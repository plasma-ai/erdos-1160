module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.PresentedGroup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.StdBasis

/-!
# A presentation of the elementary abelian ternary group

Each basis generator has cube one, and each unordered pair of distinct
generators commutes.
-/

@[expose] public section

open scoped BigOperators commutatorElement

namespace Erdos1160

/-- Indices for cube relators and commutator relators on distinct generator pairs. -/
abbrev ElementaryTernaryRelator (d : ℕ) := Fin d ⊕ ((j : Fin d) × Fin j.val)

private theorem sum_fin_val (d : ℕ) : (∑ j : Fin d, j.val) = d.choose 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc, Nat.choose_succ_succ]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.choose_one_right, add_comm]

/-- The presentation uses one relator per generator and generator pair. -/
theorem card_elementaryTernaryRelator (d : ℕ) :
    Nat.card (ElementaryTernaryRelator d) = (d + 1).choose 2 := by
  rw [Nat.card_sum, Nat.card_fin, Nat.card_sigma]
  simp only [Nat.card_fin, sum_fin_val, Nat.choose_succ_succ, Nat.choose_one_right]

private def elementaryTernaryRelatorWord {d : ℕ} :
    ElementaryTernaryRelator d → FreeGroup (Fin d)
  | Sum.inl i => FreeGroup.of i ^ 3
  | Sum.inr ⟨j, i⟩ => ⁅FreeGroup.of j, FreeGroup.of (Fin.castLE j.isLt.le i)⁆

/-- The elementary abelian ternary group has its cube and commutator presentation. -/
theorem exists_ternary_coordinate_presentation (d : ℕ) :
    ∃ (q : FreeGroup (Fin d) →* Multiplicative (Fin d → ZMod 3))
      (r : ElementaryTernaryRelator d → FreeGroup (Fin d)),
      Function.Surjective q ∧ q.ker = Subgroup.normalClosure (Set.range r) := by
  classical
  let r : ElementaryTernaryRelator d → FreeGroup (Fin d) := elementaryTernaryRelatorWord
  let R := Set.range r
  let P := PresentedGroup R
  let x (i : Fin d) : P := PresentedGroup.of i
  have hxpow (i : Fin d) : x i ^ 3 = 1 := by
    change PresentedGroup.mk R (FreeGroup.of i) ^ 3 = 1
    rw [← map_pow]
    exact PresentedGroup.one_of_mem (Set.mem_range_self (Sum.inl i))
  have hxcomm (j : Fin d) (i : Fin j.val) :
      Commute (x j) (x (Fin.castLE j.isLt.le i)) := by
    apply commutatorElement_eq_one_iff_commute.mp
    change ⁅PresentedGroup.mk R (FreeGroup.of j),
      PresentedGroup.mk R (FreeGroup.of (Fin.castLE j.isLt.le i))⁆ = 1
    rw [← map_commutatorElement]
    exact PresentedGroup.one_of_mem (Set.mem_range_self (Sum.inr ⟨j, i⟩ : ElementaryTernaryRelator d))
  have hxcomm' (i j : Fin d) : Commute (x i) (x j) := by
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (hxcomm j ⟨i.val, h⟩).symm
    · rw [Fin.ext h]
    · exact hxcomm i ⟨j.val, h⟩
  have hxcenter (i : Fin d) : x i ∈ Subgroup.center P := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact Subgroup.mem_centralizer_singleton_iff.mp
      (PresentedGroup.generated_by R (Subgroup.centralizer {x i})
        (fun j => Subgroup.mem_centralizer_singleton_iff.mpr (hxcomm' j i).eq) y)
  let : CommGroup P := { (inferInstance : Group P) with
    mul_comm := fun a b => (Subgroup.mem_center_iff.mp
      (PresentedGroup.generated_by R (Subgroup.center P) hxcenter a) b).symm }
  have hPpow (y : P) : y ^ 3 = 1 :=
    MonoidHom.mem_ker.mp (PresentedGroup.generated_by R (powMonoidHom 3 : P →* P).ker
      (fun i => MonoidHom.mem_ker.mpr (hxpow i)) y)
  let : Module (ZMod 3) (Additive P) := AddCommGroup.zmodModule fun y => by
    apply Additive.toMul.injective
    exact hPpow y.toMul
  let V := Fin d → ZMod 3
  let b := Pi.basisFun (ZMod 3) (Fin d)
  let v (i : Fin d) : Multiplicative V := Multiplicative.ofAdd (b i)
  have hVpow (y : Multiplicative V) : y ^ 3 = 1 := by
    apply Multiplicative.toAdd.injective
    change (3 : ℕ) • (y.toAdd : V) = 0
    rw [← Nat.cast_smul_eq_nsmul (ZMod 3), ZMod.natCast_self, zero_smul]
  have hrels : ∀ t ∈ R, FreeGroup.lift v t = 1 := by
    rintro _ ⟨i | ⟨j, i⟩, rfl⟩
    · change FreeGroup.lift v (FreeGroup.of i ^ 3) = 1
      rw [map_pow, FreeGroup.lift_apply_of]
      exact hVpow _
    · change FreeGroup.lift v ⁅FreeGroup.of j, FreeGroup.of (Fin.castLE j.isLt.le i)⁆ = 1
      rw [map_commutatorElement, FreeGroup.lift_apply_of, FreeGroup.lift_apply_of]
      exact (Commute.all _ _).commutator_eq
  let f : P →* Multiplicative V := PresentedGroup.toGroup hrels
  let u : V →ₗ[ZMod 3] Additive P := b.constr (ZMod 3) (fun i => Additive.ofMul (x i))
  let g : Multiplicative V →* P := u.toAddMonoidHom.toMultiplicativeLeft
  have hf_generator (i : Fin d) : f (x i) = v i := PresentedGroup.toGroup.of hrels
  have hg_basis (i : Fin d) : g (v i) = x i := by
    change (u (b i)).toMul = x i
    rw [b.constr_basis]
    rfl
  have hgf : g.comp f = MonoidHom.id P :=
    PresentedGroup.ext fun i => by
      change g (f (x i)) = x i
      rw [hf_generator, hg_basis]
  let f' : Additive P →ₗ[ZMod 3] V := (MonoidHom.toAdditiveLeft f).toZModLinearMap 3
  have hfg : f'.comp u = LinearMap.id := by
    apply b.ext
    intro i
    change (f (g (v i))).toAdd = b i
    rw [hg_basis, hf_generator]
    rfl
  have hf_inj : Function.Injective f :=
    (show Function.LeftInverse g f from fun a => DFunLike.congr_fun hgf a).injective
  have hf_surj : Function.Surjective f := by
    intro a
    refine ⟨g a, Multiplicative.toAdd.injective ?_⟩
    exact DFunLike.congr_fun hfg a.toAdd
  let q := f.comp (PresentedGroup.mk R)
  refine ⟨q, r, hf_surj.comp (PresentedGroup.mk_surjective R), ?_⟩
  ext t
  constructor
  · intro ht
    apply PresentedGroup.mk_eq_one_iff.mp
    apply hf_inj
    rw [map_one]
    exact MonoidHom.mem_ker.mp ht
  · intro ht
    apply MonoidHom.mem_ker.mpr
    change f (PresentedGroup.mk R t) = 1
    rw [PresentedGroup.mk_eq_one_iff.mpr ht, map_one]

end Erdos1160

/-- info: 'Erdos1160.exists_ternary_coordinate_presentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_ternary_coordinate_presentation
