module

public import Erdos1160.SimpleModuleCensus
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic

@[expose] public section
open scoped MonoidAlgebra
namespace Erdos1160

/-- The orbit of a fixed vector extends linearly from the coset permutation representation. -/
theorem exists_coset_module_surjection_of_fixed {k G V : Type*}
    [Field k] [Group G] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (hi : ρ.IsIrreducible) (H : Subgroup G)
    (v : V) (hv : v ≠ 0) (hfix : ∀ h : H, ρ h.val v = v) :
    ∃ f : (Representation.ofMulAction k G (G ⧸ H)).asModule →ₗ[k[G]] ρ.asModule,
      Function.Surjective f := by
  classical
  let C := G ⧸ H
  let F : C → V := Quotient.lift (fun g : G => ρ g v) (by
    intro g h hh
    have hmem := QuotientGroup.leftRel_apply.mp hh
    apply (Representation.apply_bijective ρ g⁻¹).injective
    simpa [← Module.End.mul_apply, ← map_mul] using (hfix ⟨g⁻¹*h,hmem⟩).symm)
  have hFg (g : G) (a : C) : F (g • a) = ρ g (F a) := by
    induction a using Quotient.inductionOn with
    | _ h => change ρ (g*h) v = ρ g (ρ h v); rw [map_mul]; rfl
  let B := MonoidAlgebra.basis C k
  let L := B.constr k F
  let σ := Representation.ofMulAction k G C
  have hL (a : C) : L (MonoidAlgebra.single a 1) = F a := B.constr_basis k F a
  let j : σ.IntertwiningMap ρ := ⟨L, fun g => B.ext fun a => by
    change L (σ g (B a)) = ρ g (L (B a))
    rw [show B a = MonoidAlgebra.single a 1 from rfl, Representation.ofMulAction_single, hL, hL, hFg]⟩
  let f := (Representation.IntertwiningMap.equivLinearMapAsModule σ ρ) j
  let : IsSimpleModule k[G] ρ.asModule := (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hi
  refine ⟨f, LinearMap.surjective_of_ne_zero ?_⟩
  intro hz
  have he := DFunLike.congr_fun hz (σ.asModuleEquiv.symm (MonoidAlgebra.single ((1 : G) : C) 1))
  change L (MonoidAlgebra.single ((1 : G) : C) 1) = 0 at he
  rw [hL] at he
  change ρ 1 v = 0 at he
  exact hv (by simpa using he)

/-- A Sylow subgroup fixes a nonzero vector in every nonzero representation over its prime field. -/
theorem exists_sylow_fixed_vector {p r : ℕ} [Fact p.Prime] (hr : 0 < r)
    {G : Type*} [Group G] (P : Sylow p G) (ρ : Representation (ZMod p) G (Fin r → ZMod p)) :
    ∃ v : Fin r → ZMod p, v ≠ 0 ∧ ∀ h : P, ρ h.val v = v := by
  let V := Fin r → ZMod p
  let : MulAction P V := {
    smul := fun g x => ρ g.val x
    one_smul := fun x => by change ρ 1 x = x; simp
    mul_smul := fun g h x => by change ρ (g.val*h.val) x = ρ g.val (ρ h.val x); rw [map_mul]; rfl }
  have hc : p ∣ Nat.card V := by rw [Nat.card_fun,Nat.card_fin,Nat.card_zmod]; exact dvd_pow_self p hr.ne'
  obtain ⟨v,hv,hn⟩ := P.isPGroup'.exists_fixed_point_of_prime_dvd_card_of_fixed_point V hc
    (a := (0 : V)) (MulAction.mem_fixedPoints.mpr (fun g : P => (ρ g.val).map_zero))
  exact ⟨v,Ne.symm hn, MulAction.mem_fixedPoints.mp hv⟩

end Erdos1160
