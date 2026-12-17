module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Option

/-!
# Klein four parameters for lifts of a symmetric generating pair

An automorphism of the Klein four group permutes the three nonidentity
elements. The finite check covers the lift parameters by thirteen tuples.
Five have trivial action, four have only a transposition action, and four
have both a transposition and a three-cycle.
-/

@[expose] public section

open Equiv

namespace Erdos1160

local notation "KleinOrbitGroup" => Multiplicative (ZMod 2 × ZMod 2)
private abbrev KleinPoint := Option (Fin 3)
private abbrev KleinPerm := Equiv.Perm (Fin 3)
private abbrev KleinRawLift := (Bool → KleinPerm) × KleinPoint × KleinPoint

local instance kleinOrbitFintype : Fintype KleinOrbitGroup :=
  inferInstanceAs (Fintype (ZMod 2 × ZMod 2))

local instance kleinOrbitDecidableEq : DecidableEq KleinOrbitGroup :=
  inferInstanceAs (DecidableEq (ZMod 2 × ZMod 2))

private def kleinPointValue : KleinPoint → KleinOrbitGroup
  | none => 1
  | some i => (![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1),
      Multiplicative.ofAdd (1, 1)] : Fin 3 → KleinOrbitGroup) i

private def kleinValuePoint (x : KleinOrbitGroup) : KleinPoint :=
  if x = 1 then none
  else if x = Multiplicative.ofAdd (1, 0) then some 0
  else if x = Multiplicative.ofAdd (0, 1) then some 1
  else some 2

private def kleinPointEquiv : KleinPoint ≃ KleinOrbitGroup where
  toFun := kleinPointValue
  invFun := kleinValuePoint
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def kleinPermAutEquiv (p : KleinPerm) : Equiv.Perm KleinOrbitGroup :=
  kleinPointEquiv.symm.trans (p.optionCongr.trans kleinPointEquiv)

private def kleinPermAut (p : KleinPerm) : MulAut KleinOrbitGroup where
  toEquiv := kleinPermAutEquiv p
  map_mul' := (by decide +kernel : ∀ p : KleinPerm, ∀ x y : KleinOrbitGroup,
    kleinPermAutEquiv p (x * y) = kleinPermAutEquiv p x * kleinPermAutEquiv p y) p

private theorem kleinPermAut_onPoint (p : KleinPerm) (x : KleinPoint) :
    kleinPermAut p (kleinPointEquiv x) = kleinPointEquiv (x.map p) := by
  change kleinPointEquiv (p.optionCongr (kleinPointEquiv.symm (kleinPointEquiv x))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private def kleinPermAutHom : KleinPerm →* MulAut KleinOrbitGroup where
  toFun := kleinPermAut
  map_one' := by
    apply MulEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := kleinPointEquiv.surjective x
    change kleinPermAut 1 (kleinPointEquiv y) = kleinPointEquiv y
    rw [kleinPermAut_onPoint]
    cases y <;> rfl
  map_mul' a b := by
    apply MulEquiv.ext
    intro x
    obtain ⟨y, rfl⟩ := kleinPointEquiv.surjective x
    change kleinPermAut (a * b) (kleinPointEquiv y) =
      kleinPermAut a (kleinPermAut b (kleinPointEquiv y))
    simp only [kleinPermAut_onPoint]
    cases y <;> rfl

private theorem kleinPermAutHom_injective : Function.Injective kleinPermAutHom := by
  intro a b hab
  apply Equiv.ext
  intro i
  have h := DFunLike.congr_fun hab (kleinPointEquiv (some i))
  change kleinPermAut a (kleinPointEquiv (some i)) = kleinPermAut b (kleinPointEquiv (some i)) at h
  simp only [kleinPermAut_onPoint, Option.map_some] at h
  exact Option.some.inj (kleinPointEquiv.injective h)

private theorem kleinPermAutHom_surjective : Function.Surjective kleinPermAutHom := by
  intro a
  let p : Equiv.Perm KleinPoint := kleinPointEquiv.trans (a.toEquiv.trans kleinPointEquiv.symm)
  have hnone : p none = none := by
    change kleinPointEquiv.symm (a 1) = none
    rw [map_one]
    exact kleinPointEquiv.symm_apply_apply none
  have hp : (Equiv.removeNone p).optionCongr = p := by
    rw [map_equiv_removeNone, hnone, swap_self]
    exact one_mul p
  refine ⟨Equiv.removeNone p, ?_⟩
  apply MulEquiv.ext
  intro x
  obtain ⟨y, rfl⟩ := kleinPointEquiv.surjective x
  change kleinPointEquiv ((Equiv.removeNone p).optionCongr
    (kleinPointEquiv.symm (kleinPointEquiv y))) = _
  rw [hp, Equiv.symm_apply_apply]
  exact kleinPointEquiv.apply_symm_apply (a (kleinPointEquiv y))

private def kleinRawLiftModels : Fin 13 → KleinRawLift :=
  let s : KleinPerm := swap 0 1
  let c : KleinPerm := s * swap 1 2
  let a : Bool → KleinPerm := fun _ => 1
  let b : Bool → KleinPerm := fun t => if t then 1 else s
  let d : Bool → KleinPerm := fun t => if t then c else s
  ![(a, none, none), (a, some 0, none), (a, none, some 0),
    (a, some 0, some 0), (a, some 0, some 1),
    (b, none, none), (b, some 2, none), (b, none, some 2), (b, some 2, some 2),
    (d, none, none), (d, some 2, none), (d, none, some 0), (d, some 2, some 0)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem kleinRawLiftCover : ∀ (a b : KleinPerm) (u v : KleinPoint),
    a ^ 2 = 1 → b ^ 3 = 1 → (a * b) ^ 4 = 1 → u.map a = u → v.map (a * b) = v →
    ∃ (i : Fin 13) (e : KleinPerm),
      e * a = (kleinRawLiftModels i).1 false * e ∧
      e * b = (kleinRawLiftModels i).1 true * e ∧
      u.map e = (kleinRawLiftModels i).2.1 ∧ v.map e = (kleinRawLiftModels i).2.2 := by
  decide +kernel

private def kleinLiftModels (i : Fin 13) :
    (Bool → MulAut KleinOrbitGroup) × KleinOrbitGroup × KleinOrbitGroup :=
  (fun t => kleinPermAutHom ((kleinRawLiftModels i).1 t),
    kleinPointEquiv (kleinRawLiftModels i).2.1, kleinPointEquiv (kleinRawLiftModels i).2.2)

/-- Every admissible pair of actions and relator values is equivalent to a listed tuple. -/
theorem klein_lift_cover :
    ∃ models : Fin 13 → (Bool → MulAut KleinOrbitGroup) × KleinOrbitGroup × KleinOrbitGroup,
      ∀ (a : Bool → MulAut KleinOrbitGroup) (u v : KleinOrbitGroup),
        a false ^ 2 = 1 → a true ^ 3 = 1 → (a false * a true) ^ 4 = 1 →
        a false u = u → (a false * a true) v = v →
        ∃ (i : Fin 13) (e : MulAut KleinOrbitGroup),
          (∀ t x, e (a t x) = (models i).1 t (e x)) ∧
          e u = (models i).2.1 ∧ e v = (models i).2.2 := by
  refine ⟨kleinLiftModels, ?_⟩
  intro a u v ha hb hab hu hv
  obtain ⟨p, hp⟩ := kleinPermAutHom_surjective (a false)
  obtain ⟨q, hq⟩ := kleinPermAutHom_surjective (a true)
  obtain ⟨x, rfl⟩ := kleinPointEquiv.surjective u
  obtain ⟨y, rfl⟩ := kleinPointEquiv.surjective v
  have hfp : p ^ 2 = 1 := kleinPermAutHom_injective (by rw [map_pow, hp, ha, map_one])
  have hfq : q ^ 3 = 1 := kleinPermAutHom_injective (by rw [map_pow, hq, hb, map_one])
  have hfpq : (p * q) ^ 4 = 1 := kleinPermAutHom_injective
    (by rw [map_pow, map_mul, hp, hq, hab, map_one])
  have hfx : x.map p = x := kleinPointEquiv.injective
    ((kleinPermAut_onPoint p x).symm.trans (by
      change kleinPermAutHom p (kleinPointEquiv x) = _
      rwa [hp]))
  have hfy : y.map (p * q) = y := kleinPointEquiv.injective
    ((kleinPermAut_onPoint (p * q) y).symm.trans (by
      change kleinPermAutHom (p * q) (kleinPointEquiv y) = _
      rwa [map_mul, hp, hq]))
  obtain ⟨i, e, he₀, he₁, hx, hy⟩ := kleinRawLiftCover p q x y hfp hfq hfpq hfx hfy
  refine ⟨i, kleinPermAutHom e, ?_, ?_, ?_⟩
  · intro t z
    have he : kleinPermAutHom e * a t = (kleinLiftModels i).1 t * kleinPermAutHom e := by
      cases t
      · simpa only [kleinLiftModels, map_mul, hp] using congrArg kleinPermAutHom he₀
      · simpa only [kleinLiftModels, map_mul, hq] using congrArg kleinPermAutHom he₁
    exact DFunLike.congr_fun he z
  · exact (kleinPermAut_onPoint e x).trans (congrArg kleinPointEquiv hx)
  · exact (kleinPermAut_onPoint e y).trans (congrArg kleinPointEquiv hy)

/-- info: 'Erdos1160.klein_lift_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms klein_lift_cover

end Erdos1160
