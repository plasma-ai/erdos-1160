module

public import Erdos1160.AbelianExtensionSylowCount
public import Erdos1160.IrreducibleLinearActionCensus
public import Erdos1160.OddExtensionFibers
public import Erdos1160.PrimeMatrixActionCount

/-!
# Elementary abelian extensions with irreducible quotient action
-/

@[expose] public section

namespace Erdos1160

/-- The coordinate automorphisms written as linear equivalences. -/
def elementaryCoordinateMulAutEquivLinear (p r : ℕ) [Fact p.Prime] :
    MulAut (ElementaryAbelianCoordinates p r) ≃*
      ((Fin r → ZMod p) ≃ₗ[ZMod p] (Fin r → ZMod p)) :=
  (primeCoordinateMulAutEquivGL p r).trans
    ((Matrix.GeneralLinearGroup.toLin (n := Fin r) (R := ZMod p)).trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) (Fin r → ZMod p)))

/-- Read the action on an elementary abelian coordinate group as a linear
representation over its prime field. -/
def elementaryCoordinateRepresentation (p r : ℕ) [Fact p.Prime]
    {Q : Type*} [Group Q] (φ : Q →* MulAut (ElementaryAbelianCoordinates p r)) :
    Representation (ZMod p) Q (Fin r → ZMod p) :=
  (LinearEquiv.automorphismGroup.toLinearMapMonoidHom (R := ZMod p) (M := Fin r → ZMod p)).comp
    ((elementaryCoordinateMulAutEquivLinear p r).toMonoidHom.comp φ)

@[simp]
theorem elementaryCoordinateRepresentation_apply (p r : ℕ) [Fact p.Prime]
    {Q : Type*} [Group Q] (φ : Q →* MulAut (ElementaryAbelianCoordinates p r))
    (g : Q) (x : Fin r → ZMod p) :
    elementaryCoordinateRepresentation p r φ g x = Multiplicative.toAdd (φ g (Multiplicative.ofAdd x)) := by
  change elementaryCoordinateMulAutEquivLinear p r (φ g) x = _
  simp only [elementaryCoordinateMulAutEquivLinear, primeCoordinateMulAutEquivGL,
    MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  rfl

/-- An elementary abelian extension with a minimal nontrivial normal kernel
has irreducible quotient action. -/
theorem elementaryCoordinateRepresentation_irreducible_of_minimal_normal_kernel
    (p r : ℕ) [Fact p.Prime] (hr : 0 < r) {E Q : Type*} [Group E] [Group Q]
    (S : GroupExtension (ElementaryAbelianCoordinates p r) E Q)
    (hmin : ∀ H : Subgroup E, H.Normal → H ≤ S.inl.range → H = ⊥ ∨ H = S.inl.range) :
    (elementaryCoordinateRepresentation p r S.quotientAction).IsIrreducible := by
  let ρ := elementaryCoordinateRepresentation p r S.quotientAction
  change IsSimpleOrder (Subrepresentation ρ)
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
  · intro h
    have hv : (1 : Fin r → ZMod p) ∈ (⊤ : Subrepresentation ρ).toSubmodule := Submodule.mem_top
    rw [← h] at hv
    have hz : (1 : Fin r → ZMod p) = 0 := (Submodule.mem_bot (ZMod p)).mp hv
    exact one_ne_zero (congrFun hz (⟨0, hr⟩ : Fin r))
  · intro W
    let τ : Submodule (ZMod p) (Fin r → ZMod p) ≃o Subgroup (ElementaryAbelianCoordinates p r) :=
      (AddSubgroup.toZModSubmodule p).symm.trans AddSubgroup.toSubgroup
    let L := τ W.toSubmodule
    have hstab (q : Q) (x : ElementaryAbelianCoordinates p r) (hx : x ∈ L) :
        S.quotientAction q x ∈ L := by
      have hx' : Multiplicative.toAdd x ∈ W.toSubmodule := hx
      have hy := W.apply_mem_toSubmodule q hx'
      change elementaryCoordinateRepresentation p r S.quotientAction q (Multiplicative.toAdd x) ∈
        W.toSubmodule at hy
      rw [elementaryCoordinateRepresentation_apply, ofAdd_toAdd] at hy
      exact hy
    have hnormal : (L.map S.inl).Normal := ⟨by
      rintro _ ⟨x, hx, rfl⟩ g
      exact ⟨S.quotientAction (S.rightHom g) x, hstab _ _ hx, by
        rw [GroupExtension.quotientAction_apply, S.inl_conjAct_comm]⟩⟩
    rcases hmin (L.map S.inl) hnormal (L.map_le_range S.inl) with hbot | htop
    · left
      apply Subrepresentation.toSubmodule_injective
      apply τ.injective
      apply Subgroup.map_injective S.inl_injective
      change L.map S.inl = (τ ⊥).map S.inl
      rw [τ.map_bot, Subgroup.map_bot]
      exact hbot
    · right
      apply Subrepresentation.toSubmodule_injective
      apply τ.injective
      apply Subgroup.map_injective S.inl_injective
      change L.map S.inl = (τ ⊤).map S.inl
      rw [τ.map_top, Subgroup.map_top]
      exact htop

/-- The irreducible action census and the prime-power relator code bound the
extensions of a fixed quotient by a fixed elementary abelian kernel. -/
theorem gWith_elementary_abelian_extension_le_of_irreducible_action
    (p r : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [Finite Q] :
    gWith (fun E => ∃ S : GroupExtension (ElementaryAbelianCoordinates p r) E Q,
      (elementaryCoordinateRepresentation p r S.quotientAction).IsIrreducible) (p ^ r * Nat.card Q) ≤
      Nat.card Q * p ^ (r * ((Nat.card Q).factorization p + 1).choose 2) := by
  let N := ElementaryAbelianCoordinates p r
  let V := Fin r → ZMod p
  let T := elementaryCoordinateMulAutEquivLinear p r
  let D (φ : Q →* MulAut N) := (elementaryCoordinateRepresentation p r φ).IsIrreducible
  obtain ⟨n, hn, ψ, hψ⟩ := exists_irreducible_linear_action_census (ZMod p) Q V
  let θ (i : Fin n) : Q →* MulAut N := T.symm.toMonoidHom.comp (ψ i)
  let A : Set (Q →* MulAut N) := Set.range θ
  have hA : Nat.card A ≤ Nat.card Q := by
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
  let P : Sylow p Q := default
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

/-- info: 'Erdos1160.elementaryCoordinateRepresentation_irreducible_of_minimal_normal_kernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.elementaryCoordinateRepresentation_irreducible_of_minimal_normal_kernel

/-- info: 'Erdos1160.gWith_elementary_abelian_extension_le_of_irreducible_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_elementary_abelian_extension_le_of_irreducible_action
