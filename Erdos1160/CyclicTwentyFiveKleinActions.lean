module

public import Erdos1160.CyclicPrimePowerAction
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Klein four actions on the cyclic group of order twenty-five

The automorphism group of the kernel has a unique nonidentity involution.
Every nontrivial action sends one basis element of the Klein four group to
that involution and the other to the identity, after a change of basis.
-/

@[expose] public section

namespace Erdos1160

local notation "Klein" => Multiplicative (ZMod 2 × ZMod 2)
local notation "CyclicTwentyFive" => Multiplicative (ZMod 25)
local notation "Action" => Klein →* MulAut CyclicTwentyFive

local instance cyclicTwentyFiveKleinFintype : Fintype Klein := inferInstanceAs (Fintype (ZMod 2 × ZMod 2))
local instance cyclicTwentyFiveKleinDecidableEq : DecidableEq Klein := inferInstanceAs (DecidableEq (ZMod 2 × ZMod 2))

private def firstBasis : Klein := Multiplicative.ofAdd (1, 0)
private def secondBasis : Klein := Multiplicative.ofAdd (0, 1)

private theorem klein_cases :
    ∀ z : Klein, z = 1 ∨ z = firstBasis ∨ z = secondBasis ∨ z = firstBasis * secondBasis := by
  decide +kernel

private theorem klein_mul_self : ∀ z : Klein, z * z = 1 := by
  decide +kernel

private theorem action_eq_of_basis_eq {φ ψ : Action}
    (hx : φ firstBasis = ψ firstBasis) (hy : φ secondBasis = ψ secondBasis) : φ = ψ := by
  apply MonoidHom.ext
  intro z
  rcases klein_cases z with rfl | rfl | rfl | rfl
  · rw [map_one, map_one]
  · exact hx
  · exact hy
  · rw [map_mul, map_mul, hx, hy]

private noncomputable def cyclicTwentyFiveAut : MulAut CyclicTwentyFive ≃* (ZMod 25)ˣ :=
  cast (congrArg (fun n => MulAut CyclicTwentyFive ≃* (ZMod n)ˣ) (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]))
    (IsCyclic.mulAutMulEquiv CyclicTwentyFive)

private theorem eq_of_mul_self_eq_one_of_ne_one {a b : MulAut CyclicTwentyFive}
    (ha : a * a = 1) (hb : b * b = 1) (hneA : a ≠ 1) (hneB : b ≠ 1) : a = b := by
  let e := cyclicTwentyFiveAut
  have hroot (c : MulAut CyclicTwentyFive) (hc : c * c = 1) (hne : c ≠ 1) :
      (e c : ZMod 25) = -1 := by
    have hu := congrArg e hc
    rw [map_mul, map_one] at hu
    have hval : (e c : ZMod 25) * (e c : ZMod 25) = 1 := congrArg Units.val hu
    refine (zmod_odd_prime_pow_square_roots_one Nat.prime_five (by decide)
      (r := 2) (by decide) _ hval).resolve_left ?_
    intro h
    apply hne (e.injective ?_)
    rw [map_one]
    exact Units.ext h
  exact e.injective (Units.ext ((hroot a ha hneA).trans (hroot b hb hneB).symm))

private theorem action_mul_self (φ : Action) (z : Klein) : φ z * φ z = 1 := by
  rw [← map_mul, klein_mul_self, map_one]

private def swap : Klein ≃* Klein :=
  AddEquiv.toMultiplicative AddEquiv.prodComm

private def shear : Klein ≃* Klein :=
  AddEquiv.toMultiplicative {
    toFun := fun a => (a.1 + a.2, a.2)
    invFun := fun a => (a.1 + a.2, a.2)
    left_inv := by decide +kernel
    right_inv := by decide +kernel
    map_add' := by decide +kernel }

private theorem exists_basis_of_nontrivial_action (φ : Action) (hφ : φ ≠ 1) :
    ∃ e : Klein ≃* Klein, φ (e firstBasis) ≠ 1 ∧ φ (e secondBasis) = 1 := by
  by_cases hx : φ firstBasis = 1
  · have hy : φ secondBasis ≠ 1 := fun hy => hφ (action_eq_of_basis_eq hx hy)
    exact ⟨swap, hy, hx⟩
  · by_cases hy : φ secondBasis = 1
    · exact ⟨MulEquiv.refl _, hx, hy⟩
    · have hxy := eq_of_mul_self_eq_one_of_ne_one (action_mul_self φ firstBasis)
        (action_mul_self φ secondBasis) hx hy
      refine ⟨shear, hx, ?_⟩
      change φ (firstBasis * secondBasis) = 1
      rw [map_mul, ← hxy, action_mul_self]

/-- The trivial action and one nontrivial action cover the Klein four
semidirect products with cyclic kernel of order twenty-five. -/
theorem exists_representatives_cyclic_twenty_five_klein_four_actions :
    ∃ rep : Fin 2 → (Klein →* MulAut CyclicTwentyFive),
      ∀ φ : Klein →* MulAut CyclicTwentyFive, ∃ i,
        Nonempty (CyclicTwentyFive ⋊[φ] Klein ≃* CyclicTwentyFive ⋊[rep i] Klein) := by
  classical
  let normalized (ψ : Action) := ψ firstBasis ≠ 1 ∧ ψ secondBasis = 1
  let ψ : Action := if h : ∃ f : Action, normalized f then h.choose else 1
  let rep (i : Fin 2) : Action := if i = 0 then 1 else ψ
  refine ⟨rep, fun φ => ?_⟩
  by_cases hφ : φ = 1
  · subst φ
    refine ⟨0, ?_⟩
    rw [show rep 0 = 1 from ite_eq_left rfl]
    exact ⟨MulEquiv.refl _⟩
  · obtain ⟨e, hx, hy⟩ := exists_basis_of_nontrivial_action φ hφ
    let χ : Action := φ.comp e.toMonoidHom
    have h : ∃ f : Action, normalized f := ⟨χ, hx, hy⟩
    have hψ : normalized ψ := by simpa only [ψ, dite_eq_left h] using h.choose_spec
    have heq : χ = ψ :=
      action_eq_of_basis_eq
        (eq_of_mul_self_eq_one_of_ne_one (action_mul_self χ firstBasis) (action_mul_self ψ firstBasis)
          hx hψ.1) (hy.trans hψ.2.symm)
    have hcongr (z : Klein) : φ z = ψ (e.symm z) := by
      have h' := DFunLike.congr_fun heq (e.symm z)
      change φ (e (e.symm z)) = ψ (e.symm z) at h'
      rwa [e.apply_symm_apply] at h'
    refine ⟨1, ?_⟩
    have hr : rep (1 : Fin 2) = ψ := ite_eq_right (by decide)
    rw [hr]
    refine ⟨SemidirectProduct.congr (MulEquiv.refl _) e.symm fun z => ?_⟩
    rw [hcongr z]
    ext a
    rfl

/--
info: 'Erdos1160.exists_representatives_cyclic_twenty_five_klein_four_actions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_representatives_cyclic_twenty_five_klein_four_actions

end Erdos1160
