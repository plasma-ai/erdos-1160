module

public import Erdos1160.SolvablePrimePowerCore
public import Mathlib.LinearAlgebra.Eigenspace.Pi
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# A small-dimensional irreducible obstruction at fourth prime-power odd part
-/

@[expose] public section

namespace Erdos1160

open MulAction

variable {H F V : Type*} [Group H] [Field F] [AddCommGroup V] [Module F V]
variable (ρ : H →* (V ≃ₗ[F] V))

private theorem conjugate_joint_eigenvector (R : Subgroup H) [R.Normal]
    (x : V) (μ : R → F) (hx : ∀ r : R, ρ (r : H) x = μ r • x)
    (g : H) (r : R) :
    ρ (r : H) (ρ g x) = μ (MulAut.conjNormal (H := R) g⁻¹ r) • ρ g x := by
  let s := MulAut.conjNormal (H := R) g⁻¹ r
  have hg : (r : H) * g = g * (s : H) := by
    simp [s, mul_assoc]
  calc
    ρ (r : H) (ρ g x) = ρ ((r : H) * g) x := by simp only [map_mul, LinearEquiv.mul_apply]
    _ = ρ (g * (s : H)) x := congrArg (fun h : H => ρ h x) hg
    _ = ρ g (ρ (s : H) x) := by simp only [map_mul, LinearEquiv.mul_apply]
    _ = μ s • ρ g x := by rw [hx s, map_smul]

/-- If the orbit of a common eigenvector of a normal subgroup spans the
representation, a p-subgroup with p larger than the dimension centralizes it. -/
theorem pgroup_le_centralizer_of_spanning_orbit_of_joint_eigenvector
    [FiniteDimensional F V] (hρ : Function.Injective ρ)
    {p : ℕ} [Fact p.Prime] (hDim : Module.finrank F V < p)
    (R P : Subgroup H) [R.Normal] (hP : IsPGroup p P)
    (v : V) (hv : v ≠ 0) (χ₀ : R → F)
    (heig : ∀ r : R, ρ (r : H) v = χ₀ r • v)
    (hspan : Submodule.span F (Set.range (fun g : H => ρ g v)) = ⊤) :
    P ≤ Subgroup.centralizer (R : Set H) := by
  classical
  let A (r : R) : Module.End F V := (ρ (r : H)).toLinearMap
  let changeChar (g : H) (μ : R → F) (r : R) := μ (MulAut.conjNormal (H := R) g⁻¹ r)
  have heigOrbit (g : H) (r : R) :
      A r (ρ g v) = changeChar g χ₀ r • ρ g v :=
    conjugate_joint_eigenvector ρ R v χ₀ heig g r
  have hComm (r s : R) : Commute (A r) (A s) := by
    change (A r).comp (A s) = (A s).comp (A r)
    apply LinearMap.ext_on hspan
    rintro _ ⟨g, rfl⟩
    change A r (A s (ρ g v)) = A s (A r (ρ g v))
    simp only [heigOrbit, map_smul, smul_smul, mul_comm]
  let J (μ : R → F) : Submodule F V := ⨅ r : R, (A r).maxGenEigenspace (μ r)
  have hIndep : iSupIndep J :=
    Module.End.independent_iInf_maxGenEigenspace_of_forall_mapsTo A
      (fun r s μ => Module.End.mapsTo_maxGenEigenspace_of_comm (hComm s r) μ)
  let X := {μ : R → F // ∃ x : V, x ≠ 0 ∧ ∀ r : R, A r x = μ r • x}
  let Y := {μ : R → F // J μ ≠ ⊥}
  let : Fintype Y := hIndep.fintypeNeBotOfFiniteDimensional
  have hY : Nat.card Y ≤ Module.finrank F V := by
    rw [Nat.card_eq_fintype_card]
    exact hIndep.subtype_ne_bot_le_finrank
  let f : X → Y := fun μ => ⟨μ.val, by
    obtain ⟨x, hx, he⟩ := μ.property
    have hxJ : x ∈ J μ.val := by
      change x ∈ ⨅ r, (A r).maxGenEigenspace (μ.val r)
      rw [Submodule.mem_iInf]
      intro r
      exact Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr (he r))
    intro h
    exact hx ((Submodule.mem_bot (R := F)).mp (h ▸ hxJ))⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun y : Y => y.val) h)
  let : Finite X := Finite.of_injective f hf
  have hX : Nat.card X < p := ((Nat.card_le_card_of_injective f hf).trans hY).trans_lt hDim
  let move (g : H) (μ : X) : X :=
    ⟨changeChar g μ.val, by
      obtain ⟨x, hx, he⟩ := μ.property
      refine ⟨ρ g x, fun hh => hx ((ρ g).injective (hh.trans (map_zero (ρ g)).symm)), ?_⟩
      exact conjugate_joint_eigenvector ρ R x μ.val he g⟩
  let : MulAction H X :=
    { smul := move
      one_smul := by
        intro μ
        apply Subtype.ext
        funext r
        change changeChar 1 μ.val r = μ.val r
        simp only [changeChar, inv_one, map_one]; rfl
      mul_smul := by
        intro g h μ
        apply Subtype.ext
        funext r
        change μ.val (MulAut.conjNormal (H := R) (g * h)⁻¹ r) =
          μ.val (MulAut.conjNormal (H := R) h⁻¹ (MulAut.conjNormal (H := R) g⁻¹ r))
        rw [mul_inv_rev, map_mul]; rfl }
  let : MulAction P X := MulAction.compHom X P.subtype
  have hFixed (μ : X) : μ ∈ fixedPoints P X := by
    obtain ⟨a, ha⟩ := hP.card_orbit μ
    have hb : Nat.card (orbit P μ) ≤ Nat.card X :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have ha0 : a = 0 := by
      by_contra ha0
      have hp : p ≤ p ^ a := by
        simpa only [pow_one] using
          (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (show 1 ≤ a by omega) : p ^ 1 ≤ p ^ a)
      exact hX.not_ge (hp.trans (ha ▸ hb))
    let : Fintype (orbit P μ) := Fintype.ofFinite _
    exact mem_fixedPoints_iff_card_orbit_eq_one.mpr (by
      rw [← Nat.card_eq_fintype_card, ha, ha0, pow_zero])
  intro g hg
  let t : P := ⟨g, hg⟩
  rw [Subgroup.mem_centralizer_iff]
  intro r hr
  let s : R := ⟨r, hr⟩
  apply hρ
  rw [map_mul, map_mul]
  apply LinearEquiv.toLinearMap_injective
  change (A s).comp (ρ g).toLinearMap = (ρ g).toLinearMap.comp (A s)
  apply LinearMap.ext_on hspan
  rintro _ ⟨h, rfl⟩
  let μ : X := ⟨changeChar h χ₀, ρ h v,
    fun he => hv ((ρ h).injective (he.trans (map_zero (ρ h)).symm)), heigOrbit h⟩
  have hμ : t • μ = μ := mem_fixedPoints.mp (hFixed μ) t
  change move g μ = μ at hμ
  have hχ : changeChar g μ.val s = μ.val s := congrFun (congrArg Subtype.val hμ) s
  change ρ r (ρ g (ρ h v)) = ρ g (ρ r (ρ h v))
  calc
    _ = changeChar g μ.val s • ρ g (ρ h v) :=
      conjugate_joint_eigenvector ρ R (ρ h v) μ.val (heigOrbit h) g s
    _ = μ.val s • ρ g (ρ h v) := by rw [hχ]
    _ = _ := by
      change changeChar h χ₀ s • ρ g (ρ h v) = ρ g (A s (ρ h v))
      rw [heigOrbit h s, map_smul]

private theorem span_orbit_eq_top_of_irreducible
    (hirr : ∀ W : Submodule F V, W ≠ ⊥ →
      (∀ g : H, W ≤ W.comap (ρ g).toLinearMap) → W = ⊤)
    (v : V) (hv : v ≠ 0) :
    Submodule.span F (Set.range (fun h : H => ρ h v)) = ⊤ := by
  let W := Submodule.span F (Set.range (fun h : H => ρ h v))
  apply hirr W
  · intro hW
    have hvW : v ∈ W := Submodule.subset_span ⟨1, by simp⟩
    exact hv ((Submodule.mem_bot (R := F)).mp (hW ▸ hvW))
  · intro g
    apply Submodule.map_le_iff_le_comap.mp
    rw [show W = Submodule.span F (Set.range (fun h : H => ρ h v)) from rfl,
      Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
    refine ⟨g * h, ?_⟩
    change ρ (g * h) v = ρ g (ρ h v)
    rw [map_mul]
    rfl

local instance primeFourthIrreduciblePrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- A solvable group of order `2^u * p` with trivial normal p-core cannot
act faithfully and irreducibly below dimension p if its normal binary core
has a common eigenvector. The Sylow block construction supplies that vector
in the three-dimensional application. -/
theorem false_of_irreducible_of_odd_prime_cofactor_of_joint_eigenvector
    [Finite H] [Group.IsSolvable H] [FiniteDimensional F V]
    {p u : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hH : Nat.card H = 2 ^ u * p)
    (hPcore : ∀ N : Subgroup H, N.Normal → IsPGroup p N → N = ⊥)
    (hρ : Function.Injective ρ) (hDim : Module.finrank F V < p)
    (hirr : ∀ W : Submodule F V, W ≠ ⊥ →
      (∀ g : H, W ≤ W.comap (ρ g).toLinearMap) → W = ⊤)
    (P : Sylow 2 H) (v : V) (hv : v ≠ 0) (χ₀ : P.normalCore → F)
    (heig : ∀ r : P.normalCore, ρ (r : H) v = χ₀ r • v) : False := by
  let R := P.normalCore
  have hp : p.Prime := Fact.out
  have hR : IsPGroup 2 R := P.isPGroup'.to_le P.normalCore_le
  have hc : Subgroup.centralizer (R : Set H) ≤ R :=
    centralizer_le_of_contains_normal_nilpotent R fun N hN hNil => by
      let : N.Normal := hN
      let : Group.IsNilpotent N := hNil
      have hcop : (Nat.card N).Coprime p := (hp.coprime_iff_not_dvd.mpr
        (not_dvd_card_normal_nilpotent_of_normal_pgroup_eq_bot N hPcore)).symm
      have hnd : Nat.card N ∣ 2 ^ u :=
        hcop.dvd_of_dvd_mul_right (hH ▸ N.card_subgroup_dvd_card)
      obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hnd
      exact Subgroup.normal_le_normalCore.mpr ((IsPGroup.of_card hb).le_sylow_of_normal P)
  let S : Sylow p H := Classical.choice inferInstance
  have hspan := span_orbit_eq_top_of_irreducible ρ hirr v hv
  have hle : S.toSubgroup ≤ R :=
    (pgroup_le_centralizer_of_spanning_orbit_of_joint_eigenvector ρ hρ hDim R
      S.toSubgroup S.isPGroup' v hv χ₀ heig hspan).trans hc
  have hdisj : Disjoint S.toSubgroup R :=
    IsPGroup.disjoint_of_ne p 2 hp2 _ _ S.isPGroup' hR
  have hbot : S.toSubgroup = ⊥ :=
    bot_unique ((le_inf le_rfl hle).trans (disjoint_iff_inf_le.mp hdisj))
  have hdiv : p ∣ Nat.card H := by rw [hH]; exact dvd_mul_left _ _
  exact S.ne_bot_of_dvd_card hdiv hbot

end Erdos1160

/-- info: 'Erdos1160.pgroup_le_centralizer_of_spanning_orbit_of_joint_eigenvector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.pgroup_le_centralizer_of_spanning_orbit_of_joint_eigenvector

/-- info: 'Erdos1160.false_of_irreducible_of_odd_prime_cofactor_of_joint_eigenvector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.false_of_irreducible_of_odd_prime_cofactor_of_joint_eigenvector
