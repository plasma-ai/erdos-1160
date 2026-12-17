module

public import Erdos1160.HigmanThirdLayerChart
public import Erdos1160.ThirdLayerCommutatorIdentities

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160.Higman

variable {G : Type*} [Group G]

/-- Jacobi kills the active lower coordinate on a pair of lifts
that both centralize the second layer. -/
theorem rankOne_commutator_projection_eq_zero
    (hP3 : Nat.card (exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))) = 2)
    (x u v : G)
    (hu : ∀ a : exponentTwoLayer (⊤ : Subgroup G), Commute u (a : G))
    (hv : ∀ a : exponentTwoLayer (⊤ : Subgroup G), Commute v (a : G))
    (φ : ZMod 2 → G) (hφ : Function.Injective φ) (h₀ : φ 0 = 1)
    (σ : exponentTwoLayer (⊤ : Subgroup G) → ZMod 2)
    (hσ : ∀ a : exponentTwoLayer (⊤ : Subgroup G), φ (σ a) = ⁅(a : G), x⁆) :
    σ ⟨⁅u, v⁆, ambient_commutator_mem_second u v⟩ = 0 := by
  have h₂ : ⁅⁅v, x⁆, u⁆ = 1 :=
    (hu ⟨⁅v, x⁆, ambient_commutator_mem_second v x⟩).symm.commutator_eq
  have h₃ : ⁅⁅x, u⁆, v⁆ = 1 :=
    (hv ⟨⁅x, u⁆, ambient_commutator_mem_second x u⟩).symm.commutator_eq
  have hj := thirdLayer_commutator_jacobi hP3 x u v
  rw [h₂, h₃, mul_one, mul_one] at hj
  exact hφ ((hσ _).trans (hj.trans h₀.symm))

/-- A lift of every quotient basis vector, together with ordered words
covering the kernel, generates the full group. -/
theorem thirdLayerGenerators_eq_top_of_quotient {d k : ℕ}
    (π : G →* Multiplicative (Fin d → ZMod 2)) (z : G) (y : Fin k → G) (x : Fin d → G)
    (hx : ∀ i, π (x i) = Multiplicative.ofAdd (Pi.single i 1))
    (hker : ∀ g ∈ π.ker, ∃ w : ThirdLayerCoordinate k, thirdLayerWord z y w = g) :
    closure (Set.range (thirdLayerGenerators z y x)) = ⊤ := by
  let S := closure (Set.range (thirdLayerGenerators z y x))
  have hz : z ∈ S := by
    have h := subset_closure (k := Set.range (thirdLayerGenerators z y x))
      (Set.mem_range_self ((0 : Fin (k + 1)).castAdd d))
    simpa [S, thirdLayerGenerators] using h
  have hy (j : Fin k) : y j ∈ S := by
    have h := subset_closure (k := Set.range (thirdLayerGenerators z y x))
      (Set.mem_range_self (j.succ.castAdd d))
    simpa [S, thirdLayerGenerators] using h
  have hx' (i : Fin d) : x i ∈ S := by
    have h := subset_closure (k := Set.range (thirdLayerGenerators z y x))
      (Set.mem_range_self (i.natAdd (k + 1)))
    simpa [S, thirdLayerGenerators] using h
  have hword {m : ℕ} (a : Fin m → G) (ha : ∀ i, a i ∈ S) (v : Fin m → ZMod 2) :
      bitWord a v ∈ S := by
    induction m with
    | zero => exact S.one_mem
    | succ m ih =>
      rw [bitWord]
      exact S.mul_mem (ih _ (fun i => ha i.succ) _) (S.pow_mem (ha 0) _)
  have hK : π.ker ≤ S := by
    intro a ha
    obtain ⟨w, rfl⟩ := hker a ha
    exact S.mul_mem (hword y hy w.1) (S.pow_mem hz _)
  rw [eq_top_iff]
  intro g _
  let q := bitWord x (π g).toAdd
  have hq : π q = π g := map_bitWord_coordinates π x hx _
  have hq' : q ∈ S := hword x hx' _
  have h : g * q⁻¹ ∈ π.ker := by
    change π (g * q⁻¹) = 1
    rw [map_mul, map_inv, hq, mul_inv_cancel]
  have hs := S.mul_mem (hK h) hq'
  rwa [mul_assoc, inv_mul_cancel, mul_one] at hs

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.rankOne_commutator_projection_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.rankOne_commutator_projection_eq_zero
