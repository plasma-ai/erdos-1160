module

public import Erdos1160.PrimeTimesSmaller
public import Mathlib.GroupTheory.Perm.Option

import all Erdos1160.PrimeNormalizerAction
import Mathlib.Tactic.Ring

/-!
# The order-thirty-four stabilizer on eighteen points

The normal subgroup of order seventeen acts regularly away from the fixed
point. In those coordinates its normalizer acts by translations and negation.
-/

@[expose] public section

set_option autoImplicit false

open Equiv MulAction

namespace Erdos1160

/-- Negation on the affine points, fixing infinity. -/
def order612_inversion : Perm (Option (ZMod 17)) :=
  (Equiv.neg (ZMod 17)).optionCongr

private def order612_affine (c : ZMod 17) (s : Bool) : Perm (Option (ZMod 17)) :=
  if s then (Equiv.addLeft c).optionCongr * order612_inversion else (Equiv.addLeft c).optionCongr

private theorem order612_affine_none (c : ZMod 17) (s : Bool) : order612_affine c s none = none := by
  cases s <;> rfl

private theorem order612_affine_some (c : ZMod 17) (s : Bool) (x : ZMod 17) :
    order612_affine c s (some x) = some (c + if s then -x else x) := by
  cases s <;> rfl

private theorem order612_affine_zero_false : order612_affine 0 false = 1 := by
  apply Equiv.ext
  intro x
  cases x <;> simp [order612_affine_none, order612_affine_some]

private theorem order612_affine_zero_true : order612_affine 0 true = order612_inversion := by
  apply Equiv.ext
  intro x
  cases x with
  | none => exact order612_affine_none 0 true
  | some x => rw [order612_affine_some]; exact congrArg some (zero_add (-x))

/-- The affine stabilizer on seventeen points, with infinity fixed. -/
@[no_expose] def order612AffineStabilizer : Subgroup (Perm (Option (ZMod 17))) where
  carrier := Set.range (fun v : ZMod 17 × Bool => order612_affine v.1 v.2)
  one_mem' := by exact ⟨(0, false), order612_affine_zero_false⟩
  mul_mem' := by
    rintro _ _ ⟨⟨c, s⟩, rfl⟩ ⟨⟨d, t⟩, rfl⟩
    refine ⟨(c + (if s then -d else d), Bool.xor s t), ?_⟩
    apply Equiv.ext
    intro x
    cases x with
    | none => simp only [order612_affine_none, Perm.mul_apply]
    | some x =>
      cases s <;> cases t <;>
        simp [order612_affine_some, Perm.mul_apply, Bool.xor] <;> ring
  inv_mem' := by
    rintro _ ⟨⟨c, s⟩, rfl⟩
    refine ⟨(if s then c else -c, s), ?_⟩
    apply eq_inv_iff_mul_eq_one.mpr
    apply Equiv.ext
    intro x
    cases x with
    | none => simp only [order612_affine_none, Perm.mul_apply, Perm.one_apply]
    | some x => cases s <;> simp [order612_affine_some, Perm.mul_apply]

/-- Inversion belongs to the affine stabilizer. -/
theorem order612_inversion_mem : order612_inversion ∈ order612AffineStabilizer :=
  ⟨(0, true), order612_affine_zero_true⟩

/-- Every affine permutation in the stabilizer fixes infinity. -/
theorem order612AffineStabilizer_fix_infty {u : Perm (Option (ZMod 17))}
    (hu : u ∈ order612AffineStabilizer) : u none = none := by
  obtain ⟨⟨c, s⟩, rfl⟩ := hu
  exact order612_affine_none c s

/-- Fixing the affine point zero leaves the identity and inversion. -/
theorem order612AffineStabilizer_eq_one_or_inversion_of_fix_zero
    {u : Perm (Option (ZMod 17))} (hu : u ∈ order612AffineStabilizer)
    (h : u (some 0) = some 0) : u = 1 ∨ u = order612_inversion := by
  obtain ⟨⟨c, s⟩, rfl⟩ := hu
  change order612_affine c s (some 0) = some 0 at h
  rw [order612_affine_some, neg_zero, ite_self, add_zero, Option.some.injEq] at h
  subst c
  cases s
  · exact Or.inl order612_affine_zero_false
  · exact Or.inr order612_affine_zero_true

/-- The affine stabilizer acts transitively away from infinity. -/
theorem order612AffineStabilizer_transitive (a b : ZMod 17) :
    ∃ u : order612AffineStabilizer, (u : Perm (Option (ZMod 17))) (some a) = some b := by
  refine ⟨⟨order612_affine (b - a) false, ⟨(b - a, false), rfl⟩⟩, ?_⟩
  rw [order612_affine_some]
  exact congrArg some (sub_add_cancel b a)

/-- There are thirty-four affine permutations of the given form. -/
theorem card_order612AffineStabilizer : Nat.card order612AffineStabilizer = 34 := by
  let f (v : ZMod 17 × Bool) := order612_affine v.1 v.2
  have hf : Function.Injective f := by
    rintro ⟨c, s⟩ ⟨d, t⟩ h
    have hc := congrArg (fun p : Perm (Option (ZMod 17)) => p (some 0)) h
    change order612_affine c s (some 0) = order612_affine d t (some 0) at hc
    simp only [order612_affine_some, neg_zero, ite_self, add_zero, Option.some.injEq] at hc
    subst d
    have hs := congrArg (fun p : Perm (Option (ZMod 17)) => p (some 1)) h
    change order612_affine c s (some 1) = order612_affine c t (some 1) at hs
    simp only [order612_affine_some, Option.some.injEq, add_right_inj] at hs
    have hst : s = t := (by decide +kernel : ∀ s t : Bool,
      (if s then -(1 : ZMod 17) else 1) = (if t then -1 else 1) → s = t) s t hs
    subst t
    rfl
  change Nat.card (Set.range f) = 34
  rw [Nat.card_range_of_injective hf, Nat.card_prod, Nat.card_zmod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

/-- An order-thirty-four permutation group fixing a point on eighteen points
has affine field coordinates on the complement of that point. -/
theorem order612_normalizer_action_normalize {X : Type*} [Fintype X] [DecidableEq X]
    (hX : Fintype.card X = 18) (N : Subgroup (Perm X)) (hN : Nat.card N = 34)
    (a : X) (hfix : ∀ n ∈ N, n a = a) :
    ∃ e : X ≃ Option (ZMod 17), e a = none ∧
      N.map e.permCongrHom.toMonoidHom = order612AffineStabilizer := by
  classical
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  obtain ⟨P, hPnormal, hPcard⟩ := exists_normal_prime_of_card_mul_of_lt
    (Fact.out : Nat.Prime 17) (by decide : 0 < 2) (by decide) hN
  let : P.Normal := hPnormal
  let j : P →* Perm X := N.subtype.comp P.subtype
  have hj : Function.Injective j := N.subtype_injective.comp P.subtype_injective
  obtain ⟨p, hp⟩ := exists_prime_orderOf_dvd_card' (G := P) 17 (by rw [hPcard])
  have hp1 : p ≠ 1 := by intro he; simp [he] at hp
  obtain ⟨b, hbmove⟩ : ∃ b, j p b ≠ b := by
    by_contra! h
    have he : j p = 1 := Equiv.ext h
    exact hp1 (hj (he.trans (map_one j).symm))
  have hb : b ≠ a := by
    intro h
    subst b
    exact hbmove (hfix (j p) p.val.property)
  let S : Subgroup P := (stabilizer (Perm X) b).comap j
  let : Fact (Nat.card P).Prime := ⟨hPcard.symm ▸ (Fact.out : Nat.Prime 17)⟩
  have hS : S = ⊥ := S.eq_bot_or_eq_top_of_prime_card.resolve_right fun h =>
    hbmove (show p ∈ S from h.symm ▸ Subgroup.mem_top p)
  let f (p : P) : {x : X // x ≠ a} := ⟨j p b, fun h =>
    hb ((j p).injective (h.trans (hfix (j p) p.val.property).symm))⟩
  have hfi : Function.Injective f := by
    intro u v h
    have he : j u b = j v b := congrArg Subtype.val h
    have hmem : u⁻¹ * v ∈ S := by
      change j (u⁻¹ * v) b = b
      rw [map_mul, map_inv, Perm.mul_apply, ← he]
      exact (j u).symm_apply_apply b
    rw [hS, Subgroup.mem_bot] at hmem
    exact inv_mul_eq_one.mp hmem
  have hsize : Nat.card P = Nat.card {x : X // x ≠ a} := by
    have he := Nat.card_congr (Equiv.optionSubtypeNe a)
    rw [Finite.card_option, Nat.card_eq_fintype_card (α := X), hX] at he
    rw [hPcard]
    omega
  let e0 := Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hfi, hsize⟩)
  let eP : P ≃* Multiplicative (ZMod 17) := mulEquivOfPrimeCardEq hPcard (by simp)
  let q : ZMod 17 ≃ {x : X // x ≠ a} :=
    (Multiplicative.toAdd.symm.trans eP.toEquiv.symm).trans e0
  let e : X ≃ Option (ZMod 17) := (q.optionCongr.trans (Equiv.optionSubtypeNe a)).symm
  have hea : e a = none := e.symm.injective (e.symm_apply_apply a)
  have hesymm (x : ZMod 17) : e.symm (some x) = j (eP.symm (Multiplicative.ofAdd x)) b := rfl
  have hcoord (u : P) : e (j u b) = some (eP u).toAdd := by
    apply e.symm.injective
    rw [e.symm_apply_apply, hesymm]
    change j u b = j (eP.symm (eP u)) b
    rw [eP.symm_apply_apply]
  let α := MulAut.conjNormal (H := P)
  let : IsCyclic P := isCyclic_of_prime_card hPcard
  let : Finite (MulAut P) :=
    Finite.of_injective (fun f : MulAut P => (f : P → P)) DFunLike.coe_injective
  have hAut : Nat.card (MulAut P) = 16 := by rw [IsCyclic.card_mulAut, hPcard]; decide
  have hsign (n : N) : ∃ s : Bool, ∀ u : P,
      (eP (α n u)).toAdd = (if s then -(eP u).toAdd else (eP u).toAdd) := by
    have hd : orderOf (α n) ∣ 34 := hN ▸ (orderOf_map_dvd α n).trans (orderOf_dvd_natCard n)
    have hd' : orderOf (α n) ∣ 16 := hAut ▸ orderOf_dvd_natCard (α n)
    have he : (α n) ^ 2 = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd hd hd')
    rcases aut_eq_id_or_inv_of_prime_card hPcard (α n) he with h | h
    · exact ⟨false, fun u => by rw [h]; rfl⟩
    · exact ⟨true, fun u => by rw [h u, map_inv]; rfl⟩
  have hconj (n : N) (u : P) : n.val * j u = j (α n u) * n.val := by
    have h := congrArg N.subtype (MulAut.conjNormal_apply n u)
    change j (α n u) = N.subtype (n * u.val * n⁻¹) at h
    rw [map_mul, map_mul, map_inv] at h
    simp [h, mul_assoc, j]
  have hmem (n : N) : e.permCongrHom n.val ∈ order612AffineStabilizer := by
    let x : {x : X // x ≠ a} := ⟨n.val b, fun h =>
      hb (n.val.injective (h.trans (hfix n.val n.property).symm))⟩
    obtain ⟨k, hk⟩ := e0.surjective x
    have hk' : n.val b = j k b := (congrArg Subtype.val hk).symm
    obtain ⟨s, hs⟩ := hsign n
    refine ⟨((eP k).toAdd, s), ?_⟩
    apply Equiv.ext
    intro x
    cases x with
    | none =>
      rw [order612_affine_none]
      change none = e (n.val (e.symm none))
      rw [show e.symm none = a from rfl, hfix n.val n.property, hea]
    | some x =>
      let u := eP.symm (Multiplicative.ofAdd x)
      rw [order612_affine_some]
      change some _ = e (n.val (e.symm (some x)))
      rw [hesymm]
      change some _ = e ((n.val * j u) b)
      rw [hconj, Perm.mul_apply, hk', ← Perm.mul_apply, ← map_mul, hcoord, map_mul]
      change some _ = some ((eP (α n u)).toAdd + (eP k).toAdd)
      have hu : (eP u).toAdd = x := congrArg Multiplicative.toAdd (eP.apply_symm_apply _)
      rw [hs u, hu]
      exact congrArg some (add_comm _ _)
  refine ⟨e, hea, Subgroup.eq_of_le_of_card_ge ?_ ?_⟩
  · rintro _ ⟨n, hn, rfl⟩
    exact hmem ⟨n, hn⟩
  · rw [card_order612AffineStabilizer, Subgroup.card_map_of_injective e.permCongrHom.injective, hN]

end Erdos1160

/-- info: 'Erdos1160.order612_normalizer_action_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order612_normalizer_action_normalize
