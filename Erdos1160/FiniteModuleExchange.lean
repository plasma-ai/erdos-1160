module

public import Erdos1160.FiniteModuleRetract

@[expose] public section

namespace Erdos1160.LinearRetract

open LinearMap

variable {R U V X Y Z : Type} [Ring R] [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y] [AddCommGroup Z] [Module R Z]

private theorem descend (e : (U × V) ≃ₗ[R] (X × Y)) (i : Z →ₗ[R] X × Y) (p : (X × Y) →ₗ[R] Z)
    (hpi : Function.LeftInverse p i) (hp : ∀ u, p (e (u,0)) = 0) : LinearRetract R Z V := by
  let j := (snd R U V).comp (e.symm.toLinearMap.comp i)
  let r := p.comp (e.toLinearMap.comp (inr R U V))
  refine ⟨j,r,?_⟩
  intro z
  let u := (e.symm (i z)).1
  let v := (e.symm (i z)).2
  have he : (u, 0) + (0, v) = e.symm (i z) := by simp [u,v]
  have hh := congrArg (fun s => p (e s)) he
  rw [map_add, map_add, hp, zero_add, e.apply_symm_apply, hpi] at hh
  exact hh

private theorem exchange_left (e : (U × V) ≃ₗ[R] (X × Y)) (r : X →ₗ[R] U)
    (h : ∀ u, r (e (u,0)).1 = u) :
    (∃ K : ModuleCat.{0} R, LinearRetract R K V ∧ Nonempty (X ≃ₗ[R] U × K)) ∧ LinearRetract R Y V := by
  let a := (fst R X Y).comp (e.toLinearMap.comp (inl R U V))
  let b := (snd R X Y).comp (e.toLinearMap.comp (inl R U V))
  have hr : Function.LeftInverse r a := h
  let K := ker r
  let s := prodKerEquiv a r hr
  let k := (snd R U K).comp s.symm.toLinearMap
  have hka (u : U) : k (a u) = 0 := by
    apply Subtype.ext
    change a u - a (r (a u)) = 0
    rw [hr, sub_self]
  have hks (x : K) : k x.val = x := by
    apply Subtype.ext
    change x.val - a (r x.val) = x.val
    rw [show r x.val = 0 from x.property, map_zero, sub_zero]
  constructor
  · refine ⟨ModuleCat.of R K, ?_, ⟨s.symm⟩⟩
    exact descend e ((inl R X Y).comp K.subtype) (k.comp (fst R X Y)) hks hka
  · let p := (snd R X Y) - b.comp (r.comp (fst R X Y))
    apply descend e (inr R X Y) p
    · intro y
      change y - b (r 0) = y
      rw [map_zero, map_zero, sub_zero]
    · intro u
      change (e (u,0)).2 - b (r (e (u,0)).1) = 0
      rw [h, sub_eq_zero]
      rfl

/-- Exchange an indecomposable factor across a second splitting. -/
theorem exchange (e : (U × V) ≃ₗ[R] (X × Y))
    (hlocal : ∀ a b : Module.End R U, a + b = 1 → Function.Bijective a ∨ Function.Bijective b) :
    LinearRetract R X V ∨ ∃ K : ModuleCat.{0} R, LinearRetract R K V ∧ Nonempty (X ≃ₗ[R] U × K) := by
  let a := (fst R X Y).comp (e.toLinearMap.comp (inl R U V))
  let b := (fst R U V).comp (e.symm.toLinearMap.comp (inl R X Y))
  let c := (snd R X Y).comp (e.toLinearMap.comp (inl R U V))
  let d := (fst R U V).comp (e.symm.toLinearMap.comp (inr R X Y))
  have hab : b.comp a + d.comp c = 1 := by
    apply LinearMap.ext
    intro u
    have hxy : ((e (u,0)).1, 0) + (0, (e (u,0)).2) = e (u,0) := by simp
    have he := congrArg (fun z => (e.symm z).1) hxy
    change (e.symm ((e (u,0)).1,0)).1 + (e.symm (0,(e (u,0)).2)).1 = u
    simpa only [map_add, Prod.fst_add, e.symm_apply_apply] using he
  rcases hlocal _ _ hab with hl | hr
  · let v := LinearEquiv.ofBijective (b.comp a) hl
    exact Or.inr (exchange_left e (v.symm.toLinearMap.comp b) fun u => v.symm_apply_apply u).1
  · let v := LinearEquiv.ofBijective (d.comp c) hr
    let e' := e.trans (LinearEquiv.prodComm R X Y)
    exact Or.inl (exchange_left e' (v.symm.toLinearMap.comp d) fun u => v.symm_apply_apply u).2

end Erdos1160.LinearRetract
