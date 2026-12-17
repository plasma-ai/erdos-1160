module

public import Erdos1160.TernaryOrderEightCertificate
import Mathlib.Data.Fintype.EquivFin

/-!
# Actions from two order-eight models on the cyclic product model

Each homomorphism is determined by its values on the first two generators.
Small certificates verify the representative maps and the changes of source
coordinates for every valid pair of generator images.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private abbrev ImagePair := Fin 8 × Fin 8

private local instance (i : Fin 5) : DecidableEq (OrderEightParent i) :=
  inferInstanceAs (DecidableEq (Fin 8))

private def pairEval (i j : Fin 5) (p : ImagePair) (x : Fin 8) : Fin 8 :=
  (show OrderEightParent j from p.2) ^ orderEightExp i x 1 *
    (show OrderEightParent j from p.1) ^ orderEightExp i x 0

private def IsHomPair (i j : Fin 5) (p : ImagePair) : Prop :=
  ∀ x y : Fin 8,
    pairEval i j p (parentMul i x y) = parentMul j (pairEval i j p x) (pairEval i j p y)

private instance (i j : Fin 5) (p : ImagePair) : Decidable (IsHomPair i j p) := by
  unfold IsHomPair
  infer_instance

private theorem pair_eval_images {i j : Fin 5} (h3 : orderEightGen i 2 = 1)
    (φ : OrderEightParent i →* OrderEightParent j) (x : Fin 8) :
    pairEval i j (φ (orderEightGen i 0), φ (orderEightGen i 1)) x = φ x := by
  calc
    _ = φ (orderEightGen i 1 ^ orderEightExp i x 1 *
          orderEightGen i 0 ^ orderEightExp i x 0) := by
      simp only [map_mul, map_pow, pairEval]
    _ = φ x := by
      have h := orderEight_gen_factorization i x
      rw [h3, one_pow, one_mul] at h
      exact congrArg φ h.symm

private def homOfPair (i j : Fin 5) (p : ImagePair) (hp : IsHomPair i j p) :
    OrderEightParent i →* OrderEightParent j where
  toFun := pairEval i j p
  map_one' := by
    have h := hp 0 0
    rw [parentMul_one] at h
    change (show OrderEightParent j from pairEval i j p 0) = 1
    apply mul_left_cancel (a := (show OrderEightParent j from pairEval i j p 0))
    rw [mul_one]
    exact h.symm
  map_mul' := hp

private noncomputable def autOfPair (i : Fin 5) (p : ImagePair) (hp : IsHomPair i i p)
    (hinj : Function.Injective (pairEval i i p)) : OrderEightParent i ≃* OrderEightParent i :=
  { Equiv.ofBijective (pairEval i i p) (Finite.injective_iff_bijective.mp hinj) with
    map_mul' := hp }

private theorem action_reps_of_pair_cover {i : Fin 5} {k a : ℕ} (h3 : orderEightGen i 2 = 1)
    (reps : Fin k → ImagePair) (auts : Fin a → ImagePair)
    (hrep : ∀ r, IsHomPair i 1 (reps r))
    (haut : ∀ u, IsHomPair i i (auts u) ∧ Function.Injective (pairEval i i (auts u)))
    (hcover : ∀ p, IsHomPair i 1 p → ∃ (r : Fin k) (u : Fin a), ∀ x : Fin 8,
      pairEval i 1 p x = pairEval i 1 (reps r) (pairEval i i (auts u) x)) :
    ∃ rep : Fin k → (OrderEightParent i →* OrderEightParent 1),
      ∀ φ : OrderEightParent i →* OrderEightParent 1,
        ∃ (r : Fin k) (u : OrderEightParent i ≃* OrderEightParent i),
          φ = (rep r).comp u.toMonoidHom := by
  refine ⟨fun r => homOfPair i 1 (reps r) (hrep r), fun φ => ?_⟩
  let p : ImagePair := (φ (orderEightGen i 0), φ (orderEightGen i 1))
  have he (x : Fin 8) : pairEval i 1 p x = φ x := pair_eval_images h3 φ x
  have hp : IsHomPair i 1 p := by
    intro x y
    rw [he, he, he]
    exact φ.map_mul x y
  obtain ⟨r, u, hu⟩ := hcover p hp
  refine ⟨r, autOfPair i (auts u) (haut u).1 (haut u).2, ?_⟩
  apply MonoidHom.ext
  intro x
  exact (he x).symm.trans (hu x)

private def cyclicProductReps : Fin 13 → ImagePair :=
  ![(0, 0), (0, 2), (0, 4), (0, 6), (1, 0), (1, 4), (2, 0), (2, 4), (2, 6),
    (4, 0), (4, 2), (5, 0), (6, 0)]

private def cyclicProductAuts : Fin 8 → ImagePair :=
  ![(1, 4), (1, 6), (3, 4), (3, 6), (5, 4), (5, 6), (7, 4), (7, 6)]

private def quaternionReps : Fin 5 → ImagePair :=
  ![(0, 0), (0, 2), (0, 4), (0, 6), (2, 4)]

private def quaternionAuts : Fin 6 → ImagePair :=
  ![(1, 4), (1, 5), (4, 1), (4, 5), (5, 1), (5, 4)]

/-- Thirteen actions cover the cyclic product source up to changing its generators. -/
theorem exists_order_eight_cyclic_product_action_reps :
    ∃ rep : Fin 13 → (OrderEightParent 1 →* OrderEightParent 1),
      ∀ φ : OrderEightParent 1 →* OrderEightParent 1,
        ∃ (r : Fin 13) (u : OrderEightParent 1 ≃* OrderEightParent 1),
          φ = (rep r).comp u.toMonoidHom :=
  action_reps_of_pair_cover (by decide +kernel) cyclicProductReps cyclicProductAuts
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- Five actions cover the quaternion source up to changing its generators. -/
theorem exists_order_eight_quaternion_action_reps :
    ∃ rep : Fin 5 → (OrderEightParent 4 →* OrderEightParent 1),
      ∀ φ : OrderEightParent 4 →* OrderEightParent 1,
        ∃ (r : Fin 5) (u : OrderEightParent 4 ≃* OrderEightParent 4),
          φ = (rep r).comp u.toMonoidHom :=
  action_reps_of_pair_cover (by decide +kernel) quaternionReps quaternionAuts
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- info: 'Erdos1160.exists_order_eight_cyclic_product_action_reps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_order_eight_cyclic_product_action_reps

/-- info: 'Erdos1160.exists_order_eight_quaternion_action_reps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_order_eight_quaternion_action_reps

end Erdos1160
