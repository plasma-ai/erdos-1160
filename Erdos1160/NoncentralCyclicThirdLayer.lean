module

public import Erdos1160.CyclicThirdLayerPairing

import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

open Subgroup
open scoped commutatorElement

namespace Erdos1160

variable {G : Type*} [Group G]

/-- Conjugation coordinates for a cyclic order-four third layer. -/
structure NoncentralCyclicThirdLayer (G : Type*) [Group G] where
  coord : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G)) ≃* Multiplicative (ZMod 4)
  action : G →* Multiplicative (ZMod 2)
  action_nontrivial : ∃ g, (action g).toAdd = 1
  conjugation : ∀ (g : G) (z : exponentTwoLayer (exponentTwoLayer (⊤ : Subgroup G))),
    g * (z : G) * g⁻¹ = if (action g).toAdd = 1 then (z : G)⁻¹ else z

namespace NoncentralCyclicThirdLayer

local notation "R" => exponentTwoLayer (⊤ : Subgroup G)
local notation "K" => exponentTwoLayer R

variable (C : NoncentralCyclicThirdLayer G)

private theorem binary_sq (z : Multiplicative (ZMod 2)) : z ^ 2 = 1 :=
  (congrArg (fun n : ℕ => z ^ n) (Nat.card_zmod 2).symm).trans pow_card_eq_one'

private theorem parity_eq_val (z : ZMod 4) : c4Parity z = (z.val : ZMod 2) := by
  rw [← map_natCast c4Parity, ZMod.natCast_zmod_val]

private theorem parity_eq_iff_cyclic_four_sq_eq (z t : Multiplicative (ZMod 4)) :
    c4Parity z.toAdd = c4Parity t.toAdd ↔ z ^ 2 = t ^ 2 := by
  rw [parity_eq_val, parity_eq_val, ← Multiplicative.toAdd.injective.eq_iff, toAdd_pow, toAdd_pow,
    two_nsmul, two_nsmul]
  have h : ∀ a b : ZMod 4,
      (a.val : ZMod 2) = (b.val : ZMod 2) ↔ a + a = b + b := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  exact h z.toAdd t.toAdd

/-- Reduce a cyclic third-layer coordinate modulo its order-two subgroup. -/
def parity : K →* Multiplicative (ZMod 2) where
  toFun z := Multiplicative.ofAdd (c4Parity (C.coord z).toAdd)
  map_one' := by rw [map_one, toAdd_one, map_zero]; rfl
  map_mul' z t := by rw [map_mul, toAdd_mul, map_add, ofAdd_add]

/-- The character on the ambient group vanishes on the second layer. -/
theorem action_eq_one_of_mem_second {r : G} (hr : r ∈ R) : C.action r = 1 :=
  exponentTwoLayer_top_le_ker C.action (fun _ _ => Commute.all _ _) (fun _ => binary_sq _) hr

/-- The second layer centralizes the cyclic third layer. -/
theorem commute_second_third (C : NoncentralCyclicThirdLayer G) (r : R) (z : K) : Commute (r : G) (z : G) := by
  have h := C.conjugation r z
  rw [C.action_eq_one_of_mem_second r.property, toAdd_one, ite_eq_right zero_ne_one] at h
  have hz := congrArg (fun x : G => x * r) h
  show (r : G) * (z : G) = (z : G) * (r : G)
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hz

/-- The parity of a mixed commutator is the action bit times the parity
of the second-layer square. -/
theorem mixed_parity (r : R) (x : G) :
    let hs := square_mem_exponentTwoLayer r.property
    let ht : ⁅(r : G), x⁆ ∈ K :=
      mem_sup_left (commutator_mem_commutator r.property (mem_top x))
    (C.parity ⟨⁅(r : G), x⁆, ht⟩).toAdd =
      (C.action x).toAdd * (C.parity ⟨(r : G) ^ 2, hs⟩).toAdd := by
  dsimp only
  let s : K := ⟨(r : G) ^ 2, square_mem_exponentTwoLayer r.property⟩
  let t : K := ⟨⁅(r : G), x⁆, mem_sup_left
    (commutator_mem_commutator r.property (mem_top x))⟩
  have ht : (t : G) ^ 2 = ⁅(s : G), x⁆ := (C.commute_second_third r t).commutatorElement_pow_left 2
  have hconj := C.conjugation x s⁻¹
  simp only [Subgroup.coe_inv] at hconj
  have hform : ⁅(s : G), x⁆ = (s : G) * (x * (s : G)⁻¹ * x⁻¹) := by
    simp only [commutatorElement_def, mul_assoc]
  change c4Parity (C.coord t).toAdd =
    (C.action x).toAdd * c4Parity (C.coord s).toAdd
  rcases (show ∀ u : ZMod 2, u = 0 ∨ u = 1 by decide +kernel) (C.action x).toAdd with ha | ha
  · have hcomm : ⁅(s : G), x⁆ = 1 := by
      rw [hform, hconj, ha, ite_eq_right zero_ne_one, mul_inv_cancel]
    have he : t ^ 2 = 1 := Subtype.ext (ht.trans hcomm)
    have he' : (C.coord t) ^ 2 = (1 : Multiplicative (ZMod 4)) ^ 2 := by
      rw [← map_pow, he, map_one, one_pow]
    rw [ha, zero_mul]
    exact ((parity_eq_iff_cyclic_four_sq_eq _ _).mpr he').trans (by rw [toAdd_one, map_zero])
  · have hcomm : ⁅(s : G), x⁆ = (s : G) ^ 2 := by
      rw [hform, hconj, ha, ite_eq_left rfl, inv_inv, pow_two]
    have he : t ^ 2 = s ^ 2 := Subtype.ext (ht.trans hcomm)
    have he' : (C.coord t) ^ 2 = (C.coord s) ^ 2 := by rw [← map_pow, ← map_pow, he]
    rw [ha, one_mul]
    exact (parity_eq_iff_cyclic_four_sq_eq _ _).mpr he'

/-- Every ambient square centralizes the second layer. -/
theorem commute_second_ambient_square (C : NoncentralCyclicThirdLayer G) (r : R) (x : G) : Commute (r : G) (x ^ 2) := by
  let t : K := ⟨⁅(r : G), x⁆, mem_sup_left
    (commutator_mem_commutator r.property (mem_top x))⟩
  apply commutatorElement_eq_one_iff_commute.mp
  rw [pow_two, commutatorElement_mul_right_eq_mul_conj]
  change (t : G) * x * (t : G) * x⁻¹ = 1
  simpa only [mul_assoc] using (show (t : G) * (x * (t : G) * x⁻¹) = 1 from by
    rw [C.conjugation x t]
    rcases (show ∀ u : ZMod 2, u = 0 ∨ u = 1 by decide +kernel) (C.action x).toAdd with ha | ha
    · rw [ha, ite_eq_right zero_ne_one, ← pow_two]
      have hp := C.mixed_parity r x
      dsimp only at hp
      rw [ha, zero_mul] at hp
      change c4Parity (C.coord t).toAdd = 0 at hp
      have he := (parity_eq_iff_cyclic_four_sq_eq (C.coord t) 1).mp (by rw [hp, toAdd_one, map_zero])
      rw [one_pow] at he
      have he' : t ^ 2 = 1 := C.coord.injective (by rw [map_pow, map_one, he])
      exact congrArg Subtype.val he'
    · rw [ha, ite_eq_left rfl, mul_inv_cancel])

/-- In the cyclic noncentral case the entire second layer is abelian. -/
theorem commute_second (C : NoncentralCyclicThirdLayer G) (r t : R) :
    Commute (r : G) (t : G) := by
  let S := centralizer (R : Set G)
  let q := QuotientGroup.mk' S
  have hs (x : G) : x ^ 2 ∈ S :=
    mem_centralizer_iff.mpr fun r hr => (C.commute_second_ambient_square ⟨r, hr⟩ x).eq
  have hsq (x : G ⧸ S) : x ^ 2 = 1 := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective S x
    exact (map_pow q a 2).symm.trans ((QuotientGroup.eq_one_iff _).mpr (hs a))
  have hc (x y : G ⧸ S) : Commute x y := by
    have hinv (a : G ⧸ S) : a⁻¹ = a :=
      inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hsq a)
    show x * y = y * x
    rw [← hinv (x * y), mul_inv_rev, hinv x, hinv y]
  have hR : R ≤ q.ker :=
    exponentTwoLayer_top_le_ker q (fun x y => hc (q x) (q y)) (fun x => hsq (q x))
  exact mem_centralizer_iff.mp ((QuotientGroup.eq_one_iff t.val).mp (hR t.property)) r r.property

/-- Squaring from the second layer and taking parity on the third layer. -/
def squareParity : R →* Multiplicative (ZMod 2) where
  toFun r := C.parity ⟨(r : G) ^ 2, square_mem_exponentTwoLayer r.property⟩
  map_one' := by
    change C.parity ⟨(1 : G) ^ 2, _⟩ = 1
    have he : (⟨(1 : G) ^ 2, square_mem_exponentTwoLayer (N := R) (R).one_mem⟩ : K) = 1 :=
      Subtype.ext (one_pow 2)
    rw [he, map_one]
  map_mul' r t := by
    change C.parity ⟨((r : G) * t) ^ 2, _⟩ = _
    rw [← map_mul]
    exact congrArg C.parity (Subtype.ext ((C.commute_second r t).mul_pow 2))

/-- The subgroup of the cyclic third layer with zero parity. -/
def parityKernel : Subgroup G := C.parity.ker.map (K).subtype

theorem mem_parityKernel_iff (z : K) : (z : G) ∈ C.parityKernel ↔ C.parity z = 1 := by
  constructor
  · rintro ⟨y, hy, he⟩
    have h : y = z := Subtype.ext he
    change C.parity y = 1 at hy
    rwa [h] at hy
  · intro hz
    exact ⟨z, hz, rfl⟩

theorem parityKernel_le_center : C.parityKernel ≤ center G := by
  rintro _ ⟨z, hz, rfl⟩
  change C.parity z = 1 at hz
  have hbit := congrArg Multiplicative.toAdd hz
  change c4Parity (C.coord z).toAdd = 0 at hbit
  have hs := (parity_eq_iff_cyclic_four_sq_eq (C.coord z) 1).mp (by rw [hbit, toAdd_one, map_zero])
  have hzs : z ^ 2 = 1 := C.coord.injective (by rw [map_pow, map_one, hs, one_pow])
  have hzG : (z : G)⁻¹ = (z : G) :=
    congrArg Subtype.val (inv_eq_of_mul_eq_one_left (by simpa only [pow_two] using hzs))
  apply mem_center_iff.mpr
  intro g
  have h := C.conjugation g z
  rw [hzG, ite_self] at h
  have he := congrArg (fun x : G => x * g) h
  change g * (z : G) = (z : G) * g
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using he

/-- The action-kernel centralizes the second layer modulo the parity kernel. -/
theorem mixed_mem_parityKernel_of_action_eq_one (r : R) {x : G} (hx : C.action x = 1) :
    ⁅(r : G), x⁆ ∈ C.parityKernel := by
  let t : K := ⟨⁅(r : G), x⁆, mem_sup_left
    (commutator_mem_commutator r.property (mem_top x))⟩
  apply (C.mem_parityKernel_iff t).mpr
  apply Multiplicative.toAdd.injective
  have h := C.mixed_parity r x
  dsimp only at h
  rw [hx, toAdd_one, zero_mul] at h
  exact h

/-- The square parity is nontrivial on the second layer. -/
theorem squareParity_ne_one : C.squareParity ≠ 1 := by
  intro hs
  let L := C.parityKernel
  let : L.Normal := normal_of_le_center C.parityKernel_le_center
  have hs' (r : R) : C.squareParity r = 1 := DFunLike.congr_fun hs r
  have hk : K ≤ L := by
    change ⁅R, ⊤⁆ ⊔ normalClosure ((fun x : G => x ^ 2) '' (R : Set G)) ≤ L
    apply sup_le
    · apply commutator_le.mpr
      intro r hr x _
      let t : K := ⟨⁅r, x⁆, mem_sup_left (commutator_mem_commutator hr (mem_top x))⟩
      apply (C.mem_parityKernel_iff t).mpr
      apply Multiplicative.toAdd.injective
      have h := C.mixed_parity ⟨r, hr⟩ x
      dsimp only at h
      change (C.parity t).toAdd = (C.action x).toAdd * (C.squareParity ⟨r, hr⟩).toAdd at h
      rwa [hs', toAdd_one, mul_zero] at h
    · apply normalClosure_le_normal
      rintro _ ⟨r, hr, rfl⟩
      exact (C.mem_parityKernel_iff ⟨r ^ 2, square_mem_exponentTwoLayer hr⟩).mpr (hs' ⟨r, hr⟩)
  let z := C.coord.symm (Multiplicative.ofAdd (1 : ZMod 4))
  have h := (C.mem_parityKernel_iff z).mp (hk z.property)
  change Multiplicative.ofAdd (c4Parity (C.coord z).toAdd) = Multiplicative.ofAdd 0 at h
  rw [C.coord.apply_symm_apply, toAdd_ofAdd, map_one] at h
  exact one_ne_zero (Multiplicative.ofAdd.injective h)

/-- The square parity factors through the elementary second quotient. -/
def tau : ExponentTwoLayerSpace R →ₗ[ZMod 2] ZMod 2 :=
  let f := QuotientGroup.lift ((K).subgroupOf R) C.squareParity (fun r hr => by
    change C.parity ((⟨r, hr⟩ : K) ^ 2) = 1
    rw [map_pow, binary_sq])
  let g : ExponentTwoLayerSpace R →+ ZMod 2 :=
    { toFun := fun z => (f z.toMul).toAdd
      map_zero' := by
        change (f 1).toAdd = 0
        rw [map_one, toAdd_one]
      map_add' := by
        intro x y
        change (f (x.toMul * y.toMul)).toAdd = _
        rw [map_mul, toAdd_mul] }
  g.toZModLinearMap 2

theorem tau_quotient (r : R) :
    C.tau (Additive.ofMul (QuotientGroup.mk' ((K).subgroupOf R) r)) = (C.squareParity r).toAdd := rfl

theorem tau_ne_zero : C.tau ≠ 0 := by
  intro hz
  apply C.squareParity_ne_one
  ext r
  apply Multiplicative.toAdd.injective
  rw [← C.tau_quotient, hz]
  rfl

/-- The square parity vanishes on commutators of two elements in the action kernel. -/
theorem squareParity_commutator_of_action_eq_one {x y : G}
    (hx : C.action x = 1) (hy : C.action y = 1) :
    C.squareParity ⟨⁅x,y⁆, mem_sup_left (commutator_mem_commutator (mem_top x) (mem_top y))⟩ = 1 := by
  let r : R := ⟨⁅x,y⁆, mem_sup_left (commutator_mem_commutator (mem_top x) (mem_top y))⟩
  let s : R := ⟨x ^ 2, square_mem_exponentTwoLayer (mem_top x)⟩
  have h₁ := C.mixed_mem_parityKernel_of_action_eq_one s hy
  have h₂ := C.mixed_mem_parityKernel_of_action_eq_one r hx
  have hsq : ⁅x ^ 2, y⁆ = ⁅x, ⁅x, y⁆⁆ * ⁅x, y⁆ ^ 2 := by
    rw [pow_two, commutatorElement_mul_left_eq_conj_mul]
    change MulAut.conj x ⁅x, y⁆ * ⁅x, y⁆ = _
    rw [conj_eq_commutatorElement_mul, mul_assoc, ← pow_two]
  have h := C.parityKernel.mul_mem h₂ h₁
  change ⁅⁅x, y⁆, x⁆ * ⁅x ^ 2, y⁆ ∈ C.parityKernel at h
  rw [hsq, ← commutatorElement_inv ⁅x, y⁆ x, mul_inv_cancel_left] at h
  exact (C.mem_parityKernel_iff ⟨(r : G) ^ 2, square_mem_exponentTwoLayer r.property⟩).mp h

private theorem cyclic_four_automorphism_eq_id_or_inv (f : MulAut (Multiplicative (ZMod 4))) :
    (∀ z, f z = z) ∨ (∀ z, f z = z⁻¹) := by
  let u : Multiplicative (ZMod 4) := Multiplicative.ofAdd 1
  have hu : u ^ 2 ≠ 1 := by decide
  have hs : (f u) ^ 2 ≠ 1 := by
    rw [← map_pow, ← f.map_one]
    exact fun h => hu (f.injective h)
  have hfu' : ∀ z : ZMod 4, (Multiplicative.ofAdd z : Multiplicative (ZMod 4)) ^ 2 ≠ 1 →
      Multiplicative.ofAdd z = u ∨ Multiplicative.ofAdd z = u⁻¹ := by
    intro z
    fin_cases z <;> decide
  have hfu : f u = u ∨ f u = u⁻¹ := hfu' (f u).toAdd hs
  have hpow (z : Multiplicative (ZMod 4)) : u ^ z.toAdd.val = z := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow]
    change z.toAdd.val • (1 : ZMod 4) = z.toAdd
    rw [nsmul_one, ZMod.natCast_zmod_val]
  rcases hfu with he | he
  · left
    intro z
    calc
      f z = f (u ^ z.toAdd.val) := congrArg f (hpow z).symm
      _ = z := by rw [map_pow, he, hpow]
  · right
    intro z
    calc
      f z = f (u ^ z.toAdd.val) := congrArg f (hpow z).symm
      _ = z⁻¹ := by rw [map_pow, he, inv_pow, hpow]

/-- A nontrivial binary character detecting centralizers gives conjugation coordinates
in the cyclic order-four third layer. -/
theorem exists_of_character
    (e : K ≃* Multiplicative (ZMod 4)) (a : G →* Multiplicative (ZMod 2))
    (ha : Function.Surjective a)
    (hker : ∀ x, a x = 1 ↔ ∀ z : K, Commute (z : G) x) :
    ∃ C : NoncentralCyclicThirdLayer G, C.coord = e ∧ C.action = a := by
  have ha₁ : ∃ g, (a g).toAdd = 1 := by
    obtain ⟨g, hg⟩ := ha (Multiplicative.ofAdd 1)
    exact ⟨g, congrArg Multiplicative.toAdd hg⟩
  refine ⟨⟨e, a, ha₁, ?_⟩, rfl, rfl⟩
  intro g z
  by_cases hg : (a g).toAdd = 1
  · rw [ite_eq_left hg]
    let f : MulAut (Multiplicative (ZMod 4)) := (e.symm.trans (MulAut.conjNormal g)).trans e
    rcases cyclic_four_automorphism_eq_id_or_inv f with hfix | hinv
    · exfalso
      have hcg : ∀ t : K, Commute (t : G) g := by
        intro t
        have hp : MulAut.conjNormal g t = t := e.injective (by
          have h := hfix (e t)
          change e (MulAut.conjNormal g (e.symm (e t))) = e t at h
          simpa only [e.symm_apply_apply] using h)
        have he : g * (t : G) * g⁻¹ = t := congrArg Subtype.val hp
        have hh := congrArg (fun x : G => x * g) he
        show (t : G) * g = g * (t : G)
        simpa only [mul_assoc, inv_mul_cancel, mul_one] using hh.symm
      rw [(hker g).mpr hcg, toAdd_one] at hg
      exact zero_ne_one hg
    · have hp : MulAut.conjNormal g z = z⁻¹ := e.injective (by
        have h := hinv (e z)
        change e (MulAut.conjNormal g (e.symm (e z))) = (e z)⁻¹ at h
        simpa only [e.symm_apply_apply, map_inv] using h)
      exact congrArg Subtype.val hp
  · rw [ite_eq_right hg]
    have hzero : (a g).toAdd = 0 :=
      ((show ∀ u : ZMod 2, u = 0 ∨ u = 1 by decide +kernel) (a g).toAdd).resolve_right hg
    have h₁ : a g = 1 := Multiplicative.toAdd.injective hzero
    have hc := ((hker g).mp h₁ z).symm
    rw [hc.eq, mul_assoc, mul_inv_cancel, mul_one]

/-- The conjugation character in the first elementary quotient. -/
def actionLinear : ExponentTwoLayerSpace (⊤ : Subgroup G) →ₗ[ZMod 2] ZMod 2 :=
  let f := QuotientGroup.lift ((R).subgroupOf (⊤ : Subgroup G))
    (C.action.comp (⊤ : Subgroup G).subtype) (fun r hr => C.action_eq_one_of_mem_second hr)
  let g : ExponentTwoLayerSpace (⊤ : Subgroup G) →+ ZMod 2 :=
    { toFun := fun z => (f z.toMul).toAdd
      map_zero' := by
        change (f 1).toAdd = 0
        rw [map_one, toAdd_one]
      map_add' := by
        intro x y
        change (f (x.toMul * y.toMul)).toAdd = _
        rw [map_mul, toAdd_mul] }
  g.toZModLinearMap 2

theorem actionLinear_quotient (x : G) :
    C.actionLinear (Additive.ofMul (QuotientGroup.mk' ((R).subgroupOf (⊤ : Subgroup G))
      ⟨x, mem_top x⟩)) = (C.action x).toAdd := rfl

theorem actionLinear_ne_zero : C.actionLinear ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := C.action_nontrivial
  rw [← C.actionLinear_quotient, h] at hx
  exact zero_ne_one hx

/-- The distinguished involution is precisely the next exponent-two layer. -/
theorem parityKernel_eq_fourthLayer : C.parityKernel = exponentTwoLayer K := by
  let L := C.parityKernel
  have hcent : L ≤ center G := C.parityKernel_le_center
  let : L.Normal := normal_of_le_center hcent
  have hs (z : K) : ((z : G) ^ 2) ∈ L :=
    (C.mem_parityKernel_iff (z ^ 2)).mpr (by rw [map_pow, binary_sq])
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    have hbit := congrArg Multiplicative.toAdd (show C.parity z = 1 from hz)
    change c4Parity (C.coord z).toAdd = 0 at hbit
    rw [parity_eq_val] at hbit
    have hroot : ∀ a : ZMod 4, (a.val : ZMod 2) = 0 →
        ∃ r : ZMod 4, r + r = a := by
      intro a ha
      fin_cases a
      · exact ⟨0, rfl⟩
      · exact (one_ne_zero ha).elim
      · exact ⟨1, rfl⟩
      · exact (one_ne_zero ha).elim
    obtain ⟨u, hu⟩ := hroot _ hbit
    let r := C.coord.symm (Multiplicative.ofAdd u)
    have he : r ^ 2 = z := by
      apply C.coord.injective
      apply Multiplicative.toAdd.injective
      rw [map_pow, C.coord.apply_symm_apply, toAdd_pow, toAdd_ofAdd, two_nsmul]
      exact hu
    change (z : G) ∈ exponentTwoLayer K
    rw [← he]
    exact square_mem_exponentTwoLayer r.property
  · change ⁅K, ⊤⁆ ⊔ normalClosure ((fun x : G => x ^ 2) '' (K : Set G)) ≤ L
    refine sup_le (commutator_le.mpr ?_) (normalClosure_le_normal ?_)
    · intro z hz x _
      let u : K := ⟨z, hz⟩
      have hconj := C.conjugation x u⁻¹
      simp only [Subgroup.coe_inv] at hconj
      change ⁅(u : G), x⁆ ∈ L
      rw [show ⁅(u : G), x⁆ = (u : G) * (x * (u : G)⁻¹ * x⁻¹) by
        simp only [commutatorElement_def, mul_assoc], hconj]
      split
      · rw [inv_inv, ← pow_two]
        exact hs u
      · rw [mul_inv_cancel]
        exact L.one_mem
    · rintro _ ⟨z, hz, rfl⟩
      exact hs ⟨z, hz⟩

end NoncentralCyclicThirdLayer

/-- The product form of Jacobi holds whenever the second layer is abelian. -/
theorem thirdLayer_commutator_jacobi_of_abelian_second {G : Type*} [Group G]
    (hcomm : ∀ r t : exponentTwoLayer (⊤ : Subgroup G), Commute (r : G) (t : G))
    (x y z : G) : ⁅x, ⁅y, z⁆⁆ * ⁅y, ⁅z, x⁆⁆ * ⁅z, ⁅x, y⁆⁆ = 1 := by
  let R := exponentTwoLayer (⊤ : Subgroup G)
  let : CommGroup R :=
    { (inferInstance : Group R) with
      mul_comm := fun a b => Subtype.ext (hcomm a b).eq }
  let c (a b : G) : R :=
    ⟨⁅a, b⁆, mem_sup_left (commutator_mem_commutator (mem_top a) (mem_top b))⟩
  have hsplit (a b d : G) : c (a * b) d = c a (c b d : G) * c b d * c a d := by
    apply Subtype.ext
    change ⁅a * b, d⁆ = ⁅a, ⁅b, d⁆⁆ * ⁅b, d⁆ * ⁅a, d⁆
    rw [commutatorElement_mul_left_eq_conj_mul]
    change MulAut.conj a ⁅b, d⁆ * ⁅a, d⁆ = _
    rw [conj_eq_commutatorElement_mul]
  have hinv (a b : G) : c a b = (c b a)⁻¹ := Subtype.ext (commutatorElement_inv b a).symm
  let X := c x (c y z : G)
  let Y := c z (c x y : G)
  let Z := c y (c z x : G)
  have hcyc : c (x * y) z * c (z * x) y * c (y * z) x = 1 :=
    Subtype.ext (commutatorElement_mul_left_mul x y z)
  rw [hsplit, hsplit, hsplit] at hcyc
  change (X * c y z * c x z) * (Y * c x y * c z y) * (Z * c z x * c y x) = 1 at hcyc
  rw [hinv z y, hinv z x, hinv y x] at hcyc
  have hcancel : X * Z * Y = 1 := by
    calc
      _ = (X * Z * Y) * ((c y z * (c y z)⁻¹) * (c x z * (c x z)⁻¹) * (c x y * (c x y)⁻¹)) := by simp
      _ = (X * c y z * c x z) * (Y * c x y * (c y z)⁻¹) * (Z * (c x z)⁻¹ * (c x y)⁻¹) := by ac_rfl
      _ = _ := hcyc
  exact congrArg Subtype.val hcancel

end Erdos1160

/-- info: 'Erdos1160.NoncentralCyclicThirdLayer.parityKernel_eq_fourthLayer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.NoncentralCyclicThirdLayer.parityKernel_eq_fourthLayer

/-- info: 'Erdos1160.NoncentralCyclicThirdLayer.squareParity_commutator_of_action_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.NoncentralCyclicThirdLayer.squareParity_commutator_of_action_eq_one

/-- info: 'Erdos1160.thirdLayer_commutator_jacobi_of_abelian_second' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.thirdLayer_commutator_jacobi_of_abelian_second
