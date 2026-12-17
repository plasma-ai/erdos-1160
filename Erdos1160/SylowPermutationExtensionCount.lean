module

public import Erdos1160.SylowPermutationSimpleQuotient
public import Erdos1160.ElementaryIrreducibleExtensionCount

@[expose] public section
open scoped MonoidAlgebra
namespace Erdos1160

/-- Every irreducible coordinate representation appears among the simple quotients of the Sylow coset module. -/
theorem exists_sylow_irreducible_representation_census
    (p r : ℕ) [Fact p.Prime] (hr : 0 < r) (G : Type) [Group G] [Finite G] (P : Sylow p G) :
    ∃ n : ℕ, n ≤ P.index ∧ ∃ σ : Fin n → Representation (ZMod p) G (Fin r → ZMod p),
      (∀ i, (σ i).IsIrreducible) ∧
        ∀ ρ : Representation (ZMod p) G (Fin r → ZMod p), ρ.IsIrreducible →
          ∃ i, Nonempty (ρ.Equiv (σ i)) := by
  classical
  let k := ZMod p
  let V := Fin r → ZMod p
  let C := G ⧸ P.toSubgroup
  let σ₀ := Representation.ofMulAction k G C
  let B := MonoidAlgebra.basis C k
  let : Module.Finite k (MonoidAlgebra k C) := Module.Finite.of_basis B
  have hdim : Module.finrank k σ₀.asModule = P.index := by
    rw [σ₀.asModuleEquiv.finrank_eq, Module.finrank_eq_nat_card_basis B]
    rfl
  obtain ⟨n, hn, T, _, hcover⟩ := exists_simple_quotient_module_census k k[G] σ₀.asModule
  let I := {i : Fin n // ∃ ρ : Representation k G V,
    ρ.IsIrreducible ∧ Nonempty (T i ≃ₗ[k[G]] ρ.asModule)}
  let : Fintype I := Fintype.ofFinite I
  let j := Fintype.equivFin I
  choose σ hσ hσModel using fun i : I => i.property
  refine ⟨Fintype.card I, ?_, σ ∘ j.symm, fun i => hσ (j.symm i), ?_⟩
  · exact (Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective).trans
      (by simpa using hn.trans_eq hdim)
  · intro ρ hρ
    obtain ⟨v,hv,hfix⟩ := exists_sylow_fixed_vector hr P ρ
    obtain ⟨f,hf⟩ := exists_coset_module_surjection_of_fixed ρ hρ P.toSubgroup v hv hfix
    obtain ⟨i,⟨e⟩⟩ := hcover (ModuleCat.of k[G] ρ.asModule)
      ((Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hρ) f hf
    let i' : I := ⟨i, ρ, hρ, ⟨e⟩⟩
    obtain ⟨e'⟩ := hσModel i'
    let f := e.symm.trans e'
    let fV : V ≃ₗ[k] V := ρ.asModuleEquiv.symm.trans
      ((f.restrictScalars k).trans (σ i').asModuleEquiv)
    have hEq : Nonempty (ρ.Equiv (σ i')) := by
      refine ⟨Representation.Equiv.mk fV ?_⟩
      intro g
      apply LinearMap.ext
      intro x
      change (σ i').asModuleEquiv (f (ρ.asModuleEquiv.symm (ρ g x))) =
        σ i' g ((σ i').asModuleEquiv (f (ρ.asModuleEquiv.symm x)))
      rw [Representation.asModuleEquiv_symm_map_rho, map_smul,
        Representation.asModuleEquiv_map_smul, Representation.asAlgebraHom_of]
    exact ⟨j i', by simpa only [Function.comp_apply, j.symm_apply_apply] using hEq⟩

/-- Coordinate changes give representatives of irreducible group actions. -/
theorem exists_sylow_irreducible_linear_action_census
    (p r : ℕ) [Fact p.Prime] (hr : 0 < r) (G : Type) [Group G] [Finite G] (P : Sylow p G) :
    ∃ n : ℕ, n ≤ P.index ∧ ∃ ψ : Fin n → G →* ((Fin r → ZMod p) ≃ₗ[ZMod p] (Fin r → ZMod p)),
      ∀ φ : G →* ((Fin r → ZMod p) ≃ₗ[ZMod p] (Fin r → ZMod p)),
        Representation.IsIrreducible
          ((LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R := ZMod p) (M := Fin r → ZMod p)).comp φ) →
          ∃ i, ∃ e : (Fin r → ZMod p) ≃ₗ[ZMod p] (Fin r → ZMod p), ∀ g x, ψ i g x = e (φ g (e.symm x)) := by
  let k := ZMod p
  let V := Fin r → ZMod p
  obtain ⟨n, hn, σ, _, hσ⟩ := exists_sylow_irreducible_representation_census p r hr G P
  let toEnd := LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R := k) (M := V)
  let toEquiv := LinearMap.GeneralLinearGroup.generalLinearEquiv k V
  let ψ (i : Fin n) : G →* (V ≃ₗ[k] V) := toEquiv.toMonoidHom.comp (σ i).asGroupHom
  have hψ (i : Fin n) : toEnd.comp (ψ i) = σ i := by
    apply MonoidHom.ext
    intro g
    apply LinearMap.ext
    intro x
    change toEquiv ((σ i).asGroupHom g) x = σ i g x
    simp only [toEquiv, LinearMap.GeneralLinearGroup.coeFn_generalLinearEquiv,
      Representation.asGroupHom_apply]
  refine ⟨n, hn, ψ, ?_⟩
  intro φ hφ
  obtain ⟨i, ⟨e⟩⟩ := hσ (toEnd.comp φ) hφ
  refine ⟨i, e.toLinearEquiv, ?_⟩
  intro g x
  have h := Representation.IntertwiningMap.isIntertwining (toEnd.comp φ) (σ i)
    e.toIntertwiningMap g (e.toLinearEquiv.symm x)
  symm
  calc
    e.toLinearEquiv (φ g (e.toLinearEquiv.symm x)) =
        σ i g (e.toLinearEquiv (e.toLinearEquiv.symm x)) := h
    _ = σ i g x := by rw [e.toLinearEquiv.apply_symm_apply]
    _ = ψ i g x := (congrArg (fun ρ : Representation k G V => ρ g x) (hψ i)).symm

/-- Fixed irreducible elementary extensions pay one action per Sylow coset. -/
theorem gWith_elementary_extension_le_sylow_index (p r : ℕ) [Fact p.Prime] (hr : 0 < r)
    (Q : Type) [Group Q] [Finite Q] (P : Sylow p Q) :
    gWith (fun E => ∃ S : GroupExtension (ElementaryAbelianCoordinates p r) E Q,
      (elementaryCoordinateRepresentation p r S.quotientAction).IsIrreducible) (p^r * Nat.card Q) ≤
      P.index * p ^ (r * ((Nat.card Q).factorization p + 1).choose 2) := by
  let N := ElementaryAbelianCoordinates p r
  let V := Fin r → ZMod p
  let T := elementaryCoordinateMulAutEquivLinear p r
  let D (φ : Q →* MulAut N) := (elementaryCoordinateRepresentation p r φ).IsIrreducible
  obtain ⟨n, hn, ψ, hψ⟩ := exists_sylow_irreducible_linear_action_census p r hr Q P
  let θ (i : Fin n) : Q →* MulAut N := T.symm.toMonoidHom.comp (ψ i)
  let A : Set (Q →* MulAut N) := Set.range θ
  have hA : Nat.card A ≤ P.index := by
    have hcard : Nat.card A ≤ Nat.card (Fin n) :=
      Nat.card_le_card_of_surjective _ (Set.rangeFactorization_surjective (f := θ))
    exact hcard.trans (by simpa only [Nat.card_fin] using hn)
  have hcover (E : FiniteGrp.{0}) (S : GroupExtension N E Q) (hS : D S.quotientAction) :
      ∃ e : MulAut N, (MulAut.conj e).toMonoidHom.comp S.quotientAction ∈ A := by
    obtain ⟨i, e, hei⟩ := hψ (T.toMonoidHom.comp S.quotientAction) hS
    refine ⟨T.symm e, i, ?_⟩
    apply DFunLike.ext
    intro q
    apply T.injective
    have hrep : ψ i q = e * T (S.quotientAction q) * e⁻¹ := by
      apply LinearEquiv.ext
      intro x
      exact hei q x
    change T (T.symm (ψ i q)) = T (T.symm e * S.quotientAction q * (T.symm e)⁻¹)
    rw [T.apply_symm_apply, map_mul, map_mul, map_inv, T.apply_symm_apply, hrep]
  have hN : Nat.card N = p ^ r := by
    change Nat.card (Fin r → ZMod p) = _
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hcop : (Nat.card N).Coprime P.index := by
    rw [hN]
    exact ((Fact.out : p.Prime).coprime_pow_of_not_dvd P.not_dvd_index).symm
  have h := gWith_abelian_extension_le_of_action_cover_of_predicate N Q P.toSubgroup
    P.card_eq_multiplicity hcop D A hcover
  rw [hN, ← pow_mul] at h
  exact h.trans (Nat.mul_le_mul_right _ hA)

end Erdos1160
