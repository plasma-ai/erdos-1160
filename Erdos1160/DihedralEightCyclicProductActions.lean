module

public import Erdos1160.OrderEightEncoding
import all Erdos1160.OrderEightActionCount
import Erdos1160.TernaryOrderEightCertificate

/-!
# Dihedral homomorphisms into the cyclic product of order eight

The images of the rotation and reflection both square to one. Replacing
the reflection by its product with the rotation gives ten representatives
for the resulting sixteen image pairs.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private abbrev Source := OrderEightParent 3
private abbrev Target := OrderEightParent 1

private local instance : DecidableEq Source := inferInstanceAs (DecidableEq (Fin 8))

private def imagePair : Fin 10 → Fin 8 × Fin 8 :=
  ![(0, 0), (0, 2), (0, 4), (0, 6), (2, 0), (2, 4), (4, 0), (4, 2), (6, 0), (6, 2)]

private def wordImage (c : Fin 8 × Fin 8) (x : Fin 8) : Fin 8 :=
  parentMul 1 (if x.val / 4 = 0 then 0 else c.2) (if x.val % 2 = 0 then 0 else c.1)

private theorem wordImage_zero : ∀ i : Fin 10, wordImage (imagePair i) 0 = 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem wordImage_mul : ∀ (i : Fin 10) (x y : Fin 8),
    wordImage (imagePair i) (parentMul 3 x y) =
      parentMul 1 (wordImage (imagePair i) x) (wordImage (imagePair i) y) := by
  decide +kernel

private def representative (i : Fin 10) : Source →* Target where
  toFun := wordImage (imagePair i)
  map_one' := wordImage_zero i
  map_mul' := wordImage_mul i

private def shiftReflection (b : Bool) (x : Fin 8) : Fin 8 :=
  if b then Fin.ofNat 8 ((x.val + x.val / 4) % 4 + 4 * (x.val / 4)) else x

private theorem shift_mul : ∀ (b : Bool) (x y : Fin 8),
    shiftReflection b (parentMul 3 x y) =
      parentMul 3 (shiftReflection b x) (shiftReflection b y) := by
  decide +kernel

private theorem shift_inj : ∀ (b : Bool) (x y : Fin 8),
    shiftReflection b x = shiftReflection b y → x = y := by
  decide +kernel

private noncomputable def domainEquiv (b : Bool) : Source ≃* Source where
  toEquiv := Equiv.ofBijective (shiftReflection b)
    ((show Function.Injective (shiftReflection b) from fun x y h => shift_inj b x y h).bijective_of_finite)
  map_mul' := shift_mul b

private def PairCovered (x y : Fin 8) (i : Fin 10) (b : Bool) : Prop :=
  x = wordImage (imagePair i) (shiftReflection b 1) ∧
    y = wordImage (imagePair i) (shiftReflection b 4)

private instance (x y : Fin 8) (i : Fin 10) (b : Bool) : Decidable (PairCovered x y i b) := by
  unfold PairCovered
  infer_instance

private theorem pair_cover : ∀ x y : Fin 8, parentMul 1 x x = 0 → parentMul 1 y y = 0 →
    ∃ i : Fin 10, ∃ b : Bool, PairCovered x y i b := by
  decide +kernel

private theorem target_commutes : ∀ x y : Fin 8, parentMul 1 x y = parentMul 1 y x := by
  decide +kernel

/-- Ten maps cover the homomorphisms from the dihedral table of order
eight into the cyclic-product table, up to precomposition by a source
automorphism. -/
theorem exists_dihedral_eight_cyclic_product_hom_representatives :
    ∃ rep : Fin 10 → (OrderEightParent 3 →* OrderEightParent 1),
      ∀ φ : OrderEightParent 3 →* OrderEightParent 1,
        ∃ (i : Fin 10) (u : OrderEightParent 3 ≃* OrderEightParent 3),
          φ = (rep i).comp u.toMonoidHom := by
  refine ⟨representative, fun φ => ?_⟩
  let r := orderEightGen 3 0
  let s := orderEightGen 3 1
  have hs : s ^ 2 = 1 := by decide +kernel
  have hrs : (r * s) ^ 2 = 1 := by decide +kernel
  have hy : φ s ^ 2 = 1 := by rw [← map_pow, hs, map_one]
  have hx : φ r ^ 2 = 1 := by
    have h : (φ r * φ s) ^ 2 = 1 := by rw [← map_mul, ← map_pow, hrs, map_one]
    have hc : Commute (φ r) (φ s) := target_commutes (φ r) (φ s)
    rwa [hc.mul_pow, hy, mul_one] at h
  obtain ⟨i, b, h⟩ := pair_cover (φ r) (φ s)
    (show φ r * φ r = (1 : Target) from by rw [← pow_two, hx])
    (show φ s * φ s = (1 : Target) from by rw [← pow_two, hy])
  refine ⟨i, domainEquiv b, ?_⟩
  apply order_eight_hom_ext
  intro j
  fin_cases j
  · exact h.1
  · exact h.2
  · change φ (orderEightGen 3 2) = ((representative i).comp (domainEquiv b).toMonoidHom) (orderEightGen 3 2)
    rw [show orderEightGen 3 2 = 1 by decide +kernel, map_one, map_one]

/--
info: 'Erdos1160.exists_dihedral_eight_cyclic_product_hom_representatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_dihedral_eight_cyclic_product_hom_representatives

end Erdos1160
