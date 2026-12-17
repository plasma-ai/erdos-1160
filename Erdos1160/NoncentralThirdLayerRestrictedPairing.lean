module

public import Erdos1160.ExponentTwoGanea

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

variable {G : Type*} [Group G]

/-- Mixed commutators in a central layer descend to a binary scalar pairing
when the kernels of both quotient maps commute with the opposite subgroup. -/
theorem exists_scalarMixedPairing_of_central_values
    {W V : Type*} [AddCommGroup W] [Module (ZMod 2) W] [AddCommGroup V] [Module (ZMod 2) V]
    {E H L : Subgroup G} (hL : L ≤ center G) (hE : ⁅E, ⊤⁆ ≤ L)
    (π : E →* Multiplicative W) (hπ : Function.Surjective π)
    (ρ : H →* Multiplicative V) (hρ : Function.Surjective ρ)
    (hπker : ∀ r ∈ π.ker, ∀ h : H, Commute (r : G) (h : G))
    (hρker : ∀ h ∈ ρ.ker, ∀ r : E, Commute (r : G) (h : G))
    (e : L ≃* Multiplicative (ZMod 2)) :
    ∃ b : W →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2, ∀ (r : E) (h : H),
      ((e.symm (Multiplicative.ofAdd (b (π r).toAdd (ρ h).toAdd))) : G) = ⁅(r : G), (h : G)⁆ := by
  let U := Multiplicative (ZMod 2)
  have hmem (r : E) (h : H) : ⁅(r : G), (h : G)⁆ ∈ L :=
    hE (commutator_mem_commutator r.property (mem_top (h : G)))
  let f (r : E) : H →* U := e.toMonoidHom.comp <|
    ((centralCommutatorRight hL hE r).comp H.subtype).codRestrict L (hmem r)
  have hkill (r : E) : ρ.ker ≤ (f r).ker := by
    intro h hh
    change e ⟨⁅(r : G), (h : G)⁆, hmem r h⟩ = 1
    rw [← e.map_one]
    exact congrArg e (Subtype.ext (hρker h hh r).commutator_eq)
  let v : (H ⧸ ρ.ker) ≃* Multiplicative V := QuotientGroup.liftEquiv ρ.ker hρ rfl
  let g (r : E) : Multiplicative V →* U :=
    (QuotientGroup.lift ρ.ker (f r) (hkill r)).comp v.symm.toMonoidHom
  have hg (r : E) (h : H) : g r (ρ h) = f r h := by
    change QuotientGroup.lift ρ.ker (f r) (hkill r) (v.symm (ρ h)) = _
    have hv : v (QuotientGroup.mk' ρ.ker h) = ρ h := rfl
    rw [← hv, v.symm_apply_apply]
    rfl
  let t : E →* (Multiplicative V →* U) := {
    toFun := g
    map_one' := by
      ext a
      obtain ⟨h, rfl⟩ := hρ a
      change g (1 : E) (ρ h) = 1
      rw [hg, ← e.map_one]
      exact congrArg e (Subtype.ext (commutatorElement_one_left (h : G)))
    map_mul' a b := by
      ext v'
      obtain ⟨h, rfl⟩ := hρ v'
      change g (a * b) (ρ h) = g a (ρ h) * g b (ρ h)
      rw [hg, hg, hg]
      change e ⟨_, _⟩ = e ⟨_, _⟩ * e ⟨_, _⟩
      rw [← e.map_mul]
      exact congrArg e (Subtype.ext ((centralCommutatorLeft hL hE (h : G)).map_mul a b)) }
  have ht : π.ker ≤ t.ker := by
    intro r hr
    change t r = 1
    ext a
    obtain ⟨h, rfl⟩ := hρ a
    change g r (ρ h) = 1
    rw [hg, ← e.map_one]
    exact congrArg e (Subtype.ext (hπker r hr h).commutator_eq)
  let w : (E ⧸ π.ker) ≃* Multiplicative W := QuotientGroup.liftEquiv π.ker hπ rfl
  let m : Multiplicative W →* (Multiplicative V →* U) :=
    (QuotientGroup.lift π.ker t ht).comp w.symm.toMonoidHom
  have hm (r : E) : m (π r) = t r := by
    change QuotientGroup.lift π.ker t ht (w.symm (π r)) = _
    have hw : w (QuotientGroup.mk' π.ker r) = π r := rfl
    rw [← hw, w.symm_apply_apply]
    rfl
  let a : W →+ (V →ₗ[ZMod 2] ZMod 2) := {
    toFun x := (show V →+ ZMod 2 from (m (Multiplicative.ofAdd x)).toAdditive).toZModLinearMap 2
    map_zero' := by
      apply LinearMap.ext
      intro y
      change (m 1 (Multiplicative.ofAdd y)).toAdd = 0
      rw [map_one]
      rfl
    map_add' x y := by
      apply LinearMap.ext
      intro z
      change (m (Multiplicative.ofAdd x * Multiplicative.ofAdd y) (Multiplicative.ofAdd z)).toAdd = _
      rw [map_mul]
      rfl }
  refine ⟨a.toZModLinearMap 2, fun r h => ?_⟩
  change ((e.symm (m (π r) (ρ h))) : G) = _
  rw [hm]
  change ((e.symm (g r (ρ h))) : G) = _
  rw [hg]
  change ((e.symm (e ⟨_, _⟩)) : G) = _
  rw [e.symm_apply_apply]
  rfl

end Erdos1160

/-- info: 'Erdos1160.exists_scalarMixedPairing_of_central_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_scalarMixedPairing_of_central_values
