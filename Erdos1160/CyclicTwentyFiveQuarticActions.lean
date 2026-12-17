module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Cyclic order-four actions on a cyclic group of order twenty-five

The image of a generator is a fourth root of unity in the unit group modulo
twenty-five. Inverting the generator pairs the two roots of order four and
leaves the roots of orders one and two fixed.
-/

@[expose] public section

namespace Erdos1160

local notation "Four" => Multiplicative (ZMod 4)
local notation "TwentyFive" => Multiplicative (ZMod 25)

private noncomputable def cyclicTwentyFiveAut : MulAut TwentyFive ≃* (ZMod 25)ˣ :=
  cast (congrArg (fun n => MulAut TwentyFive ≃* (ZMod n)ˣ) (by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]))
    (IsCyclic.mulAutMulEquiv TwentyFive)

private def quarticRootIndex (u : ZMod 25) : Fin 3 :=
  if u = 1 then 0 else if u = -1 then 1 else 2

private theorem quartic_roots_same_index :
    ∀ u v : ZMod 25, u ^ 4 = 1 → v ^ 4 = 1 →
      quarticRootIndex u = quarticRootIndex v → u = v ∨ u * v = 1 := by
  decide +kernel

/-- There are at most three semidirect product types for cyclic order-four actions
on the cyclic group of order twenty-five. -/
theorem exists_representatives_cyclic_twenty_five_cyclic_four_actions :
    ∃ rep : Fin 3 → (Four →* MulAut TwentyFive), ∀ φ : Four →* MulAut TwentyFive, ∃ i,
      Nonempty (TwentyFive ⋊[φ] Four ≃* TwentyFive ⋊[rep i] Four) := by
  classical
  let x : Four := Multiplicative.ofAdd 1
  have hgen (y : Four) : y ∈ Subgroup.zpowers x := by
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective y.toAdd
    exact ⟨n, Multiplicative.toAdd.injective (by simpa [x] using hn)⟩
  have hx : x ^ 4 = 1 := by decide +kernel
  let Action := Four →* MulAut TwentyFive
  let value (φ : Action) : ZMod 25 := cyclicTwentyFiveAut (φ x)
  have hvalue (φ : Action) : value φ ^ 4 = 1 := by
    have he : φ x ^ 4 = 1 := by rw [← map_pow, hx, map_one]
    have hu := congrArg cyclicTwentyFiveAut he
    rw [map_pow, map_one] at hu
    exact congrArg Units.val hu
  let index (φ : Action) := quarticRootIndex (value φ)
  let rep (i : Fin 3) : Action := if h : ∃ φ, index φ = i then h.choose else 1
  refine ⟨rep, fun φ => ⟨index φ, ?_⟩⟩
  have hall : ∃ ψ, index ψ = index φ := ⟨φ, rfl⟩
  have hrep : index (rep (index φ)) = index φ := by
    simpa only [rep, dite_eq_left hall] using hall.choose_spec
  let ψ := rep (index φ)
  change Nonempty (TwentyFive ⋊[φ] Four ≃* TwentyFive ⋊[ψ] Four)
  rcases quartic_roots_same_index (value φ) (value ψ) (hvalue φ) (hvalue ψ)
      hrep.symm with he | hi
  · have hf : φ x = ψ x := cyclicTwentyFiveAut.injective (Units.ext he)
    have hφ : φ = ψ := (MonoidHom.eq_iff_eq_on_generator hgen φ ψ).2 hf
    rw [hφ]
    exact ⟨MulEquiv.refl _⟩
  · have hf : φ x * ψ x = 1 := by
      apply cyclicTwentyFiveAut.injective
      apply Units.ext
      rw [map_mul, map_one]
      exact hi
    let e : Four ≃* Four := MulEquiv.inv Four
    have hφ : φ = ψ.comp e.toMonoidHom := by
      apply (MonoidHom.eq_iff_eq_on_generator hgen _ _).2
      change φ x = ψ x⁻¹
      rw [map_inv]
      exact eq_inv_of_mul_eq_one_left hf
    refine ⟨SemidirectProduct.congr (MulEquiv.refl TwentyFive) e ?_⟩
    intro y
    have hy : φ y = ψ (e y) := DFunLike.congr_fun hφ y
    rw [hy]
    ext z
    rfl

/--
info: 'Erdos1160.exists_representatives_cyclic_twenty_five_cyclic_four_actions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_representatives_cyclic_twenty_five_cyclic_four_actions

end Erdos1160
