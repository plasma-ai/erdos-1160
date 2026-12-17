module

public import Erdos1160.BinaryC4Pairing
public import Erdos1160.ExponentTwoLayerChildren
import Mathlib.LinearAlgebra.BilinearMap

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- The parity map from the cyclic group of order four to its quotient of order two. -/
def c4Parity : ZMod 4 →+* ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

private theorem c4Parity_even {z : Multiplicative (ZMod 4)} (hz : z ^ 2 = 1) :
    c4Parity z.toAdd = 0 := by
  rw [c4EvenBit_toAdd z hz, map_natCast]
  simp [Nat.cast_mul, show (2 : ZMod 2) = 0 by decide]

private theorem binary_group_sq (z : Multiplicative (ZMod 2)) : z ^ 2 = 1 :=
  (congrArg (fun n : ℕ => z ^ n) (Nat.card_zmod 2).symm).trans pow_card_eq_one'

private theorem centralLayer_commutator_sq {G : Type*} [Group G] {R : Subgroup G}
    (hcent : exponentTwoLayer R ≤ center G) (r : R) (x : G) : ⁅(r : G), x⁆ ^ 2 = 1 := by
  have hcomm : Commute (r : G) ⁅(r : G), x⁆ :=
    mem_center_iff.mp (hcent (mem_sup_left (commutator_mem_commutator r.property (mem_top x)))) _
  rw [hcomm.commutatorElement_pow_left]
  exact commutatorElement_eq_one_iff_mul_comm.mpr
    ((mem_center_iff.mp (hcent (square_mem_exponentTwoLayer r.property)) x).symm)

/-- For a central cyclic third layer of order four, the full commutator action
is binary. Its value selects the identity or the unique involution in that layer. -/
theorem exists_cyclicThirdLayer_commutator_pairing {G : Type*} [Group G]
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
    let W := ExponentTwoLayerSpace R
    let v (x : G) : V := Additive.ofMul (QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G)) ⟨x, mem_top x⟩)
    let w (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    ∀ e : K ≃* Multiplicative (ZMod 4),
      ∃ c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2,
        ∀ (y : R) (x : G),
          ((e.symm (Multiplicative.ofAdd ((2 * (c (w y) (v x)).val : ℕ) : ZMod 4))) : G) =
            ⁅(y : G), x⁆ := by
  dsimp only
  intro e
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let V := ExponentTwoLayerSpace (⊤ : Subgroup G)
  let W := ExponentTwoLayerSpace R
  let C := Multiplicative (ZMod 4)
  let qV := QuotientGroup.mk' (R.subgroupOf (⊤ : Subgroup G))
  let qW := QuotientGroup.mk' (K.subgroupOf R)
  have hRK : ⁅R, ⊤⁆ ≤ K := le_sup_left
  let f (y : R) : G →* C := e.toMonoidHom.comp
    ((centralCommutatorRight hcent hRK y).codRestrict K
      (fun x => hRK (commutator_mem_commutator y.property (mem_top x))))
  have hf (y : R) (x : G) : f y x ^ 2 = 1 := by
    change (e ⟨⁅(y : G), x⁆, _⟩) ^ 2 = 1
    rw [← map_pow, ← map_one e]
    exact congrArg e (Subtype.ext (centralLayer_commutator_sq hcent y x))
  have hker (y : R) : R ≤ (f y).ker :=
    exponentTwoLayer_top_le_ker (f y) (fun x z => Commute.all _ _) (hf y)
  let r (y : R) : ExponentTwoLayerQuotient (⊤ : Subgroup G) →* C :=
    QuotientGroup.lift (R.subgroupOf (⊤ : Subgroup G))
      ((f y).comp (⊤ : Subgroup G).subtype) (fun x hx => hker y hx)
  have hr (y : R) (x : (⊤ : Subgroup G)) : r y (qV x) = f y x := rfl
  let t : R →* (ExponentTwoLayerQuotient (⊤ : Subgroup G) →* C) :=
    { toFun := r
      map_one' := by
        apply MonoidHom.ext
        intro y
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G)) y
        change r 1 (qV x) = 1
        rw [hr]
        change e ⟨⁅((1 : R) : G), (x : G)⁆, _⟩ = 1
        rw [← map_one e]
        exact congrArg e (Subtype.ext (commutatorElement_one_left (x : G)))
      map_mul' := by
        intro y z
        apply MonoidHom.ext
        intro u
        obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G)) u
        change r (y * z) (qV x) = r y (qV x) * r z (qV x)
        rw [hr, hr, hr]
        change e ⟨_, _⟩ = e ⟨_, _⟩ * e ⟨_, _⟩
        rw [← map_mul e]
        exact congrArg e (Subtype.ext ((centralCommutatorLeft hcent hRK (x : G)).map_mul y z)) }
  have ht : K.subgroupOf R ≤ t.ker := by
    intro y hy
    change t y = 1
    apply MonoidHom.ext
    intro u
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (R.subgroupOf (⊤ : Subgroup G)) u
    change r y (qV x) = 1
    rw [hr]
    change e ⟨⁅(y : G), (x : G)⁆, _⟩ = 1
    rw [← map_one e]
    exact congrArg e (Subtype.ext (commutatorElement_eq_one_iff_mul_comm.mpr
      ((mem_center_iff.mp (hcent hy) (x : G)).symm)))
  let m := QuotientGroup.lift (K.subgroupOf R) t ht
  let bit (y : W) (x : V) := c4EvenBit (m y.toMul x.toMul)
  have hmsq (y : W) (x : V) : (m y.toMul x.toMul) ^ 2 = 1 := by
    rw [← map_pow, exponentTwoLayerQuotient_sq (⊤ : Subgroup G), map_one]
  have hl (y z : W) (x : V) : bit (y + z) x = bit y x + bit z x := by
    change c4EvenBit (m (y.toMul * z.toMul) x.toMul) = _
    rw [map_mul, MonoidHom.mul_apply]
    exact c4EvenBit_mul _ _ (hmsq y x) (hmsq z x)
  have hright (y : W) (x z : V) : bit y (x + z) = bit y x + bit y z := by
    change c4EvenBit (m y.toMul (x.toMul * z.toMul)) = _
    rw [map_mul]
    exact c4EvenBit_mul _ _ (hmsq y x) (hmsq y z)
  have hzeroL (x : V) : bit 0 x = 0 := by
    change c4EvenBit (m 1 x.toMul) = 0
    rw [map_one, MonoidHom.one_apply, c4EvenBit_one]
  have hzeroR (y : W) : bit y 0 = 0 := by
    change c4EvenBit (m y.toMul 1) = 0
    rw [map_one, c4EvenBit_one]
  have hscalar : ∀ u : ZMod 2, u = 0 ∨ u = 1 := by decide +kernel
  let c : W →ₗ[ZMod 2] V →ₗ[ZMod 2] ZMod 2 :=
    LinearMap.mk₂ _ bit hl (fun u y x => by rcases hscalar u with rfl | rfl <;> simp [hzeroL])
      hright (fun u y x => by rcases hscalar u with rfl | rfl <;> simp [hzeroR])
  refine ⟨c, fun y x => ?_⟩
  let x' : (⊤ : Subgroup G) := ⟨x, mem_top x⟩
  have hb : m (qW y) (qV x') = f y x := hr y x'
  change ((e.symm (Multiplicative.ofAdd ((2 * (c4EvenBit (m (qW y) (qV x'))).val : ℕ) : ZMod 4))) : G) =
    ⁅(y : G), x⁆
  rw [hb, ← c4EvenBit_toAdd _ (hf y x), ofAdd_toAdd]
  change ((e.symm (e ⟨_, _⟩)) : G) = _
  rw [e.symm_apply_apply]
  rfl

/-- In the cyclic order-four third layer, the parity of a lower square
is a nonzero functional on the second quotient and kills every ambient
commutator class. -/
theorem exists_cyclicThirdLayer_square_parity {G : Type*} [Group G]
    (hcent : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≤ center G) :
    let R := exponentTwoLayer (⊤ : Subgroup G)
    let K := exponentTwoLayer R
    let W := ExponentTwoLayerSpace R
    let w (y : R) : W := Additive.ofMul (QuotientGroup.mk' (K.subgroupOf R) y)
    (∀ r t : R, Commute (r : G) (t : G)) →
    ∀ e : K ≃* Multiplicative (ZMod 4),
      ∃ τ : W →ₗ[ZMod 2] ZMod 2, τ ≠ 0 ∧
        (∀ y : R, τ (w y) = c4Parity (e ⟨(y : G) ^ 2, square_mem_exponentTwoLayer y.property⟩).toAdd) ∧
        ∀ x y : G, τ (w ⟨⁅x, y⁆, mem_sup_left (commutator_mem_commutator (mem_top x) (mem_top y))⟩) = 0 := by
  dsimp only
  intro hRcomm e
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let K := exponentTwoLayer R
  let W := ExponentTwoLayerSpace R
  let qW := QuotientGroup.mk' (K.subgroupOf R)
  let w (y : R) : W := Additive.ofMul (qW y)
  let p : K →* Multiplicative (ZMod 2) :=
    { toFun := fun z => Multiplicative.ofAdd (c4Parity (e z).toAdd)
      map_one' := by rw [map_one e, toAdd_one, map_zero]; rfl
      map_mul' := by intro x y; rw [map_mul e, toAdd_mul, map_add]; rfl }
  let square : R →* K :=
    { toFun := fun y => ⟨(y : G) ^ 2, square_mem_exponentTwoLayer y.property⟩
      map_one' := Subtype.ext (one_pow 2)
      map_mul' := fun y z => Subtype.ext ((hRcomm y z).mul_pow 2) }
  let s := p.comp square
  have hs : K.subgroupOf R ≤ s.ker := by
    intro y hy
    let z : K := ⟨y, hy⟩
    change p (z ^ 2) = 1
    rw [map_pow, binary_group_sq]
  let m := QuotientGroup.lift (K.subgroupOf R) s hs
  let g : W →+ ZMod 2 :=
    { toFun := fun y => (m y.toMul).toAdd
      map_zero' := by
        change (m 1).toAdd = 0
        rw [map_one]
        rfl
      map_add' := by
        intro y z
        change (m (y.toMul * z.toMul)).toAdd = (m y.toMul).toAdd + (m z.toMul).toAdd
        rw [map_mul]
        rfl }
  let τ := g.toZModLinearMap 2
  have hτ (y : R) : τ (w y) = c4Parity (e (square y)).toAdd := rfl
  let L := p.ker.map K.subtype
  have hLK : L ≤ K := map_subtype_le p.ker
  let : L.Normal := normal_of_le_center (hLK.trans hcent)
  have hL (z : K) : (z : G) ∈ L ↔ p z = 1 := by
    constructor
    · rintro ⟨y, hy, he⟩
      have h : y = z := Subtype.ext he
      exact h ▸ hy
    · intro hz
      exact ⟨z, hz, rfl⟩
  have hcommL : ⁅R, ⊤⁆ ≤ L := by
    apply commutator_le.mpr
    intro y hy x _
    let u : K := ⟨⁅y, x⁆, mem_sup_left (commutator_mem_commutator hy (mem_top x))⟩
    apply (hL u).mpr
    have hu : (e u) ^ 2 = 1 := by
      rw [← map_pow, ← map_one e]
      exact congrArg e (Subtype.ext (centralLayer_commutator_sq hcent ⟨y, hy⟩ x))
    exact congrArg Multiplicative.ofAdd (c4Parity_even hu)
  have hτne : τ ≠ 0 := by
    intro hz
    have hKL : K ≤ L := by
      change ⁅R, ⊤⁆ ⊔ normalClosure ((fun a : G => a ^ 2) '' (R : Set G)) ≤ L
      refine sup_le hcommL (normalClosure_le_normal ?_)
      rintro _ ⟨y, hy, rfl⟩
      let r : R := ⟨y, hy⟩
      apply (hL (square r)).mpr
      have h := DFunLike.congr_fun hz (w r)
      rw [hτ] at h
      exact congrArg Multiplicative.ofAdd h
    let z := e.symm (Multiplicative.ofAdd (1 : ZMod 4))
    have h := (hL z).mp (hKL z.property)
    change Multiplicative.ofAdd (c4Parity (e (e.symm (Multiplicative.ofAdd (1 : ZMod 4)))).toAdd) =
      Multiplicative.ofAdd 0 at h
    rw [e.apply_symm_apply, toAdd_ofAdd, map_one] at h
    exact one_ne_zero (Multiplicative.ofAdd.injective h)
  refine ⟨τ, hτne, hτ, ?_⟩
  intro x y
  let r : R := ⟨⁅x, y⁆, mem_sup_left (commutator_mem_commutator (mem_top x) (mem_top y))⟩
  have h₁ : ⁅x ^ 2, y⁆ ∈ L :=
    hcommL (commutator_mem_commutator (square_mem_exponentTwoLayer (mem_top x)) (mem_top y))
  have h₂ : ⁅x, ⁅x, y⁆⁆ ∈ L := by
    rw [← commutatorElement_inv ⁅x, y⁆ x]
    exact L.inv_mem (hcommL (commutator_mem_commutator r.property (mem_top x)))
  have h₃ : ⁅x ^ 2, y⁆ = ⁅x, ⁅x, y⁆⁆ * ⁅x, y⁆ ^ 2 := by
    rw [pow_two, commutatorElement_mul_left_eq_conj_mul]
    change MulAut.conj x ⁅x, y⁆ * ⁅x, y⁆ = _
    rw [conj_eq_commutatorElement_mul, mul_assoc, ← pow_two]
  have hsq : (square r : G) ∈ L := by
    have h := L.mul_mem (L.inv_mem h₂) h₁
    rwa [h₃, inv_mul_cancel_left] at h
  rw [hτ r]
  exact Multiplicative.ofAdd.injective ((hL (square r)).mp hsq)

end Erdos1160

/-- info: 'Erdos1160.exists_cyclicThirdLayer_commutator_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_cyclicThirdLayer_commutator_pairing

/-- info: 'Erdos1160.exists_cyclicThirdLayer_square_parity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_cyclicThirdLayer_square_parity
