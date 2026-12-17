module

public import Erdos1160.SplitActionCount
import Erdos1160.CyclicPrimePowerAction
import Erdos1160.ElementaryTwoActions
import all Erdos1160.KleinLiftOrbits
import all Erdos1160.OrderTwicePrimeSquare

/-!
# Conjugacy of order-eighteen actions on the Klein four group

An order-eighteen group is a split extension of a cyclic or elementary
abelian group of order nine. Normalize the images of its generators
simultaneously in the permutation group on the three nonidentity
elements of the Klein four group.
-/

@[expose] public section

open CategoryTheory Equiv

namespace Erdos1160

private abbrev K := Multiplicative (ZMod 2 × ZMod 2)
private abbrev Nine := Multiplicative (ZMod 9)
private abbrev Plane := Multiplicative (ZMod 3 × ZMod 3)
private abbrev Two := Multiplicative (ZMod 2)
private abbrev A := Perm (Fin 3)

private noncomputable def asPerm : MulAut K ≃* A :=
  (MulEquiv.ofBijective kleinPermAutHom
    ⟨kleinPermAutHom_injective, kleinPermAutHom_surjective⟩).symm

private def rotation : A where
  toFun := ![1, 2, 0]
  invFun := ![2, 0, 1]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def transposition : A where
  toFun := ![1, 0, 2]
  invFun := ![1, 0, 2]
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def involutionCode (i : Bool) : A := if i then transposition else 1

private def cyclicCode (i : Fin 2 × Bool) : A × A × A :=
  ((![1, rotation] : Fin 2 → A) i.1, 1, involutionCode i.2)

private def planePairCode (i : Fin 5) : A × A :=
  ![(1, 1), (1, rotation), (rotation, 1), (rotation, rotation), (rotation, rotation⁻¹)] i

private def planeCode (i : Fin 5 × Bool) : A × A × A :=
  ((planePairCode i.1).1, (planePairCode i.1).2, involutionCode i.2)

private theorem cyclic_codes_cover :
    ∀ x z : A, x ^ 9 = 1 → z ^ 2 = 1 →
      ∃ (i : Fin 2 × Bool) (e : A),
        (e * x * e⁻¹, 1, e * z * e⁻¹) = cyclicCode i := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem plane_codes_cover :
    ∀ x y z : A, x ^ 9 = 1 → y ^ 9 = 1 → z ^ 2 = 1 →
      ∃ (i : Fin 5 × Bool) (e : A),
        (e * x * e⁻¹, e * y * e⁻¹, e * z * e⁻¹) = planeCode i := by
  decide +kernel

private def twoGenerator : Two := Multiplicative.ofAdd 1

private theorem two_generator_cases : ∀ t : Two, t = 1 ∨ t = twoGenerator := by
  decide +kernel

private theorem two_generator_sq : twoGenerator ^ 2 = 1 := by decide +kernel

private noncomputable def actionCode {N : Type} [Group N] {σ : Two →* MulAut N}
    (a b : N) (φ : N ⋊[σ] Two →* MulAut K) : A × A × A :=
  (asPerm (φ (SemidirectProduct.inl a)),
    asPerm (φ (SemidirectProduct.inl b)),
    asPerm (φ (SemidirectProduct.inr twoGenerator)))

private theorem action_eq_of_code_eq {N : Type} [Group N] {σ : Two →* MulAut N}
    {a b : N} (hgen : ∀ u : N, ∃ i j : ℕ, u = a ^ i * b ^ j)
    {φ ψ : N ⋊[σ] Two →* MulAut K} (h : actionCode a b φ = actionCode a b ψ) : φ = ψ := by
  have ha := asPerm.injective (congrArg Prod.fst h)
  have hb := asPerm.injective (congrArg (fun x : A × A × A => x.2.1) h)
  have ht := asPerm.injective (congrArg (fun x : A × A × A => x.2.2) h)
  apply SemidirectProduct.hom_ext
  · apply MonoidHom.ext
    intro u
    obtain ⟨i, j, rfl⟩ := hgen u
    simp only [MonoidHom.comp_apply, map_mul, map_pow, ha, hb]
  · apply MonoidHom.ext
    intro t
    rcases two_generator_cases t with rfl | rfl
    · simp
    · exact ht

private theorem code_conjugates_to_representative {N : Type} [Group N] {σ : Two →* MulAut N}
    {I : Type} (a b : N) (hgen : ∀ u : N, ∃ i j : ℕ, u = a ^ i * b ^ j)
    (codes : I → A × A × A)
    (hcover : ∀ φ : N ⋊[σ] Two →* MulAut K,
      ∃ (i : I) (e : A),
        let t := actionCode a b φ
        (e * t.1 * e⁻¹, e * t.2.1 * e⁻¹, e * t.2.2 * e⁻¹) = codes i) :
    ∃ rep : I → (N ⋊[σ] Two →* MulAut K),
      ∀ φ, ∃ i, Nonempty (K ⋊[φ] (N ⋊[σ] Two) ≃* K ⋊[rep i] (N ⋊[σ] Two)) := by
  classical
  let H := N ⋊[σ] Two
  let rep (i : I) : H →* MulAut K :=
    if h : ∃ ψ : H →* MulAut K, actionCode a b ψ = codes i then h.choose else 1
  refine ⟨rep, fun φ => ?_⟩
  obtain ⟨i, e, he⟩ := hcover φ
  let t := asPerm.symm e
  let ψ := (MulAut.conj t).toMonoidHom.comp φ
  have hj (x : H) : asPerm (ψ x) = e * asPerm (φ x) * e⁻¹ := by
    change asPerm (t * φ x * t⁻¹) = _
    rw [map_mul, map_mul, map_inv]
    simp only [t, MulEquiv.apply_symm_apply]
  have hψ : actionCode a b ψ = codes i := by
    simpa only [actionCode, hj] using he
  have hex : ∃ ψ : H →* MulAut K, actionCode a b ψ = codes i := ⟨ψ, hψ⟩
  have hrep : actionCode a b (rep i) = codes i := by
    simpa only [rep, dite_eq_left hex] using hex.choose_spec
  have heq : ψ = rep i := action_eq_of_code_eq hgen (hψ.trans hrep.symm)
  exact ⟨i, ⟨heq ▸ (SemidirectProduct.congr' (φ₁ := φ) t (MulEquiv.refl H))⟩⟩

private theorem cyclic_klein_action_cover (σ : Two →* MulAut Nine) :
    ∃ rep : (Fin 2 × Bool) → (Nine ⋊[σ] Two →* MulAut K),
      ∀ φ, ∃ i, Nonempty (K ⋊[φ] (Nine ⋊[σ] Two) ≃* K ⋊[rep i] (Nine ⋊[σ] Two)) := by
  let a : Nine := Multiplicative.ofAdd 1
  have hgen : ∀ u : Nine, ∃ i : Fin 9, u = a ^ i.val := by decide +kernel
  refine code_conjugates_to_representative a 1 ?_ cyclicCode ?_
  · intro u
    obtain ⟨i, hi⟩ := hgen u
    exact ⟨i, 0, by simpa only [pow_zero, mul_one] using hi⟩
  · intro φ
    let f := asPerm.toMonoidHom.comp φ
    let x := SemidirectProduct.inl (φ := σ) a
    let z := SemidirectProduct.inr (φ := σ) twoGenerator
    have ha : a ^ 9 = 1 := by decide +kernel
    have hx : f x ^ 9 = 1 := by
      change f (SemidirectProduct.inl a) ^ 9 = 1
      simp only [← map_pow, ha, map_one]
    have hz : f z ^ 2 = 1 := by
      change f (SemidirectProduct.inr twoGenerator) ^ 2 = 1
      simp only [← map_pow, two_generator_sq, map_one]
    obtain ⟨i, t, ht⟩ := cyclic_codes_cover (f x) (f z) hx hz
    exact ⟨i, t, by simpa only [actionCode, map_one,
      mul_one, mul_inv_cancel, f, x, z, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] using ht⟩

private theorem plane_klein_action_cover (σ : Two →* MulAut Plane) :
    ∃ rep : (Fin 5 × Bool) → (Plane ⋊[σ] Two →* MulAut K),
      ∀ φ, ∃ i, Nonempty (K ⋊[φ] (Plane ⋊[σ] Two) ≃* K ⋊[rep i] (Plane ⋊[σ] Two)) := by
  let a : Plane := Multiplicative.ofAdd (1, 0)
  let b : Plane := Multiplicative.ofAdd (0, 1)
  have hgen : ∀ u : Plane, ∃ i j : Fin 3, u = a ^ i.val * b ^ j.val := by decide +kernel
  refine code_conjugates_to_representative a b ?_ planeCode ?_
  · intro u
    obtain ⟨i, j, h⟩ := hgen u
    exact ⟨i, j, h⟩
  · intro φ
    let f := asPerm.toMonoidHom.comp φ
    have hN (u : Plane) : u ^ 9 = 1 := (by decide +kernel : ∀ u : Plane, u ^ 9 = 1) u
    have hP (u : Plane) : f (SemidirectProduct.inl u) ^ 9 = 1 := by
      simp only [← map_pow, hN, map_one]
    have hT : f (SemidirectProduct.inr twoGenerator) ^ 2 = 1 := by
      simp only [← map_pow, two_generator_sq, map_one]
    exact plane_codes_cover _ _ _ (hP a) (hP b) hT

/-- At most 38 groups cover the Klein four split extensions over order eighteen. -/
theorem exists_order_eighteen_klein_action_models_sharp :
    ∃ (M : Type) (_ : Finite M) (model : M → FiniteGrp.{0}), Nat.card M ≤ 38 ∧
      ∀ (H : Type) [Group H] [Finite H], Nat.card H = 18 →
        ∀ φ : H →* MulAut (Multiplicative (ZMod 2 × ZMod 2)),
          ∃ i, Nonempty ((Multiplicative (ZMod 2 × ZMod 2) ⋊[φ] H) ≃* model i) := by
  classical
  let (D : Type) [Group D] [Finite D] : Finite (MulAut D) := Finite.of_injective
    (fun e : MulAut D => (e : D → D)) DFunLike.coe_injective
  let (D A : Type) [Group D] [Group A] [Finite D] [Finite A] : Finite (D →* A) :=
    Finite.of_injective (fun e : D →* A => (e : D → A)) DFunLike.coe_injective
  let (D Q : Type) [Group D] [Group Q] [Finite D] [Finite Q]
      (φ : Q →* MulAut D) : Finite (D ⋊[φ] Q) :=
    Finite.of_equiv (D × Q) SemidirectProduct.equivProd.symm
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨rep, hrep⟩ := exists_representatives_plane_two_actions (p := 3) (by decide)
  choose cyclicRep hCyclicRep using cyclic_klein_action_cover
  choose planeRep hPlaneRep using plane_klein_action_cover
  let C := Two →* MulAut Nine
  let M := (C × (Fin 2 × Bool)) ⊕ (Fin 3 × (Fin 5 × Bool))
  let model : M → FiniteGrp.{0}
    | Sum.inl (a, i) => FiniteGrp.of (K ⋊[cyclicRep a i] (Nine ⋊[a] Two))
    | Sum.inr (j, i) => FiniteGrp.of (K ⋊[planeRep (rep j) i] (Plane ⋊[rep j] Two))
  refine ⟨M, inferInstance, model, ?_, ?_⟩
  · have hC : Nat.card C ≤ 2 :=
      card_cyclic_prime_pow_actions_le Nat.prime_three (by decide) (by decide : 0 < 2)
    rw [Nat.card_sum, Nat.card_prod C (Fin 2 × Bool),
      Nat.card_prod (Fin 3) (Fin 5 × Bool)]
    have h4 : Nat.card (Fin 2 × Bool) = 4 := by
      rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card]
      decide
    have h10 : Nat.card (Fin 5 × Bool) = 10 := by
      rw [Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card]
      decide
    rw [h4, h10, Nat.card_fin]
    omega
  · intro H _ _ hH φ
    rcases order_twice_prime_square_models Nat.prime_three (by decide) H hH with
      ⟨a, ⟨e⟩⟩ | ⟨a, ⟨e⟩⟩
    · let f := SemidirectProduct.congr' (φ₁ := φ) (MulEquiv.refl K) e
      obtain ⟨i, ⟨u⟩⟩ := hCyclicRep a _
      exact ⟨Sum.inl (a, i), ⟨f.trans u⟩⟩
    · obtain ⟨j, ⟨e'⟩⟩ := hrep a
      let f := SemidirectProduct.congr' (φ₁ := φ) (MulEquiv.refl K) (e.trans e')
      obtain ⟨i, ⟨u⟩⟩ := hPlaneRep (rep j) _
      exact ⟨Sum.inr (j, i), ⟨f.trans u⟩⟩

end Erdos1160

/--
info: 'Erdos1160.exists_order_eighteen_klein_action_models_sharp' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_order_eighteen_klein_action_models_sharp
