module

public import Erdos1160.NormalOddHall
public import Erdos1160.SylowCore
public import Erdos1160.Classes
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Data.Fintype.Powerset

/-!
# Semidirect quotient models over a fixed odd Hall group
-/

@[expose] public section

open MulAction
open scoped Pointwise

namespace Erdos1160

local instance oddHallCatalogPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A subgroup of the chosen Sylow two-subgroup acts by its own automorphisms. -/
def oddHallCatalogAction {A : Type} [Group A] (S : Sylow 2 (MulAut A))
    (U : Subgroup S) : U →* MulAut A := (S : Subgroup (MulAut A)).subtype.comp U.subtype

/-- The model indexed by a subgroup of a chosen Sylow two-subgroup. -/
def oddHallCatalogModel {A : Type} [Group A] [Finite A] (S : Sylow 2 (MulAut A))
    (U : Subgroup S) : FiniteGrp.{0} := by
  let : Finite (MulAut A) := Finite.of_injective (fun f : MulAut A => (f : A → A)) DFunLike.coe_injective
  let : Finite (A ⋊[oddHallCatalogAction S U] U) :=
    Finite.of_equiv (A × U) SemidirectProduct.equivProd.symm
  exact FiniteGrp.of (A ⋊[oddHallCatalogAction S U] U)

/-- An odd self-centralizing Hall subgroup presents its ambient group as a
semidirect product from the catalog over any isomorphic Hall model. -/
theorem exists_mulEquiv_oddHallCatalogModel {G A : Type} [Group G] [Finite G] [Group A] [Finite A]
    (S : Sylow 2 (MulAut A)) (H : Subgroup G) [H.Normal]
    {a q : ℕ} (hG : Nat.card G = 2 ^ a * q) (hH : Nat.card H = q) (hq : Odd q)
    (hcentral : Subgroup.centralizer (H : Set G) = H) (eH : H ≃* A) :
    ∃ U : Subgroup S, Nonempty (G ≃* oddHallCatalogModel S U) := by
  let : Finite (MulAut A) := Finite.of_injective (fun f : MulAut A => (f : A → A)) DFunLike.coe_injective
  let P : Sylow 2 G := default
  have hP := (sylow_card_index_of_card_eq_prime_pow_mul P hG hq.not_two_dvd_nat).1
  have hcop : q.Coprime (2 ^ a) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hq.not_two_dvd_nat).symm.pow_right a
  have hc : H.IsComplement' (P : Subgroup G) :=
    Subgroup.isComplement'_of_coprime (by rw [hH, hP, hG, mul_comm]) (by rwa [hH, hP])
  let φ : P →* MulAut H := H.normalizerMonoidHom.comp (Subgroup.inclusion (H.normalizer_eq_top ▸ le_top))
  have hφ : Function.Injective φ := by
    apply (injective_iff_map_eq_one _).2
    intro p hp
    have hpH : (p : G) ∈ H := by
      rw [← hcentral, ← conjNormal_ker_eq_centralizer, MonoidHom.mem_ker]
      exact hp
    apply Subtype.ext
    exact Subgroup.disjoint_def.mp hc.disjoint hpH p.property
  let f : P →* MulAut A := (MulAut.congr eH).toMonoidHom.comp φ
  have hf : Function.Injective f := (MulAut.congr eH).injective.comp hφ
  let e₀ : H ⋊[φ] P ≃* G := SemidirectProduct.mulEquivSubgroup hc
  have hr := P.isPGroup'.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  obtain ⟨R, hR⟩ := hr.exists_le_sylow
  obtain ⟨g, hg⟩ := exists_smul_eq (MulAut A) R S
  let ψ : P →* MulAut A := (MulAut.conj g).toMonoidHom.comp f
  have hψ (p : P) : ψ p ∈ (S : Subgroup (MulAut A)) := by
    change MulAut.conj g (f p) ∈ (S : Set (MulAut A))
    rw [← hg, Sylow.coe_smul]
    exact Set.smul_mem_smul_set (hR ⟨p, rfl⟩)
  let r : P →* S := ψ.codRestrict (S : Subgroup (MulAut A)) hψ
  have hr' : Function.Injective r := by
    intro x y hxy
    apply hf
    exact (MulAut.conj g).injective (congrArg (fun u : S => (u : MulAut A)) hxy)
  let U := r.range
  let eP : P ≃* U := MonoidHom.ofInjective hr'
  let eA : H ≃* A := eH.trans g
  have he (p : P) : (φ p).trans eA = eA.trans (oddHallCatalogAction S U (eP p)) := by
    ext x
    change eA (φ p x) = (g * f p * g⁻¹) (eA x)
    simp [eA, f, MulAut.mul_apply, MulAut.inv_apply]
  exact ⟨U, ⟨e₀.symm.trans (SemidirectProduct.congr eA eP he)⟩⟩

end Erdos1160

/-- info: 'Erdos1160.exists_mulEquiv_oddHallCatalogModel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_mulEquiv_oddHallCatalogModel
