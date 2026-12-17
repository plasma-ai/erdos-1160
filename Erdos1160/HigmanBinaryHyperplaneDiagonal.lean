module

public import Erdos1160.HigmanJacobiDiagonal

import Erdos1160.HigmanBinaryRankOnePencil

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

private theorem finrank_ker_of_nonzero_binary_functional
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {d : ℕ}
    (hd : Module.finrank (ZMod 2) V = d + 1)
    (a : V →ₗ[ZMod 2] ZMod 2) (ha : a ≠ 0) :
    Module.finrank (ZMod 2) a.ker = d := by
  obtain ⟨v, hv⟩ := exists_binary_evaluation_one a ha
  have hs : Function.Surjective a := fun x => ⟨x • v, by rw [map_smul, hv, smul_eq_mul, mul_one]⟩
  have h := a.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self, hd] at h
  omega

/-- Adjoin the normal coordinate to a system of coordinates on a binary hyperplane. -/
private theorem exists_extension_of_binary_hyperplane_coordinates
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {d : ℕ}
    (a : V →ₗ[ZMod 2] ZMod 2) (ha : a ≠ 0)
    (v : a.ker ≃ₗ[ZMod 2] (Fin d → ZMod 2)) :
    ∃ e : V ≃ₗ[ZMod 2] (Fin (d + 1) → ZMod 2), (∀ x, e x 0 = a x) ∧
      ∀ x : a.ker, Fin.tail (e x) = v x := by
  obtain ⟨u, hu⟩ := exists_binary_evaluation_one a ha
  let p : V →ₗ[ZMod 2] a.ker :=
    (LinearMap.id - a.smulRight u).codRestrict a.ker (fun x => by
      rw [LinearMap.mem_ker]
      change a (x - a x • u) = 0
      rw [map_sub, map_smul, hu, smul_eq_mul, mul_one, sub_self])
  have hp (x : V) : (p x : V) = x - a x • u := rfl
  let f : V →ₗ[ZMod 2] (Fin (d + 1) → ZMod 2) :=
    LinearMap.pi (φ := fun _ => ZMod 2) (Fin.cons a (fun i => (LinearMap.proj i).comp (v.toLinearMap.comp p)))
  have hf₀ (x : V) : f x 0 = a x := rfl
  have hf₁ (x : V) (i : Fin d) : f x i.succ = v (p x) i := rfl
  have hmap (x : V) : x = a x • u + p x := by
    rw [hp, add_comm (a x • u), sub_add_cancel]
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have h₀ := (hf₀ x).symm.trans ((congrFun h 0).trans (hf₀ y))
      have h₁ : p x = p y := v.injective (funext fun i =>
        (hf₁ x i).symm.trans ((congrFun h i.succ).trans (hf₁ y i)))
      exact (hmap x).trans (by rw [h₀, h₁, ← hmap y])
    · intro y
      let z := v.symm (Fin.tail y)
      let x := y 0 • u + (z : V)
      have hza : a z = 0 := LinearMap.mem_ker.mp z.property
      have hx : a x = y 0 := by
        change a (y 0 • u + ↑z) = y 0
        rw [map_add, map_smul, hu, hza, smul_eq_mul, mul_one, add_zero]
      have hpz : p x = z := by
        apply Subtype.ext
        rw [hp, hx]
        change y 0 • u + (z : V) - y 0 • u = z
        rw [add_sub_cancel_left]
      refine ⟨x, funext fun i => Fin.cases ?_ (fun j => ?_) i⟩
      · exact (hf₀ x).trans hx
      · rw [hf₁, hpz]
        exact congrFun (v.apply_symm_apply (Fin.tail y)) j
  let e := LinearEquiv.ofBijective f hf
  refine ⟨e, hf₀, fun z => ?_⟩
  have hpz : p z = z := by
    apply Subtype.ext
    rw [hp, LinearMap.mem_ker.mp z.property, zero_smul, sub_zero]
  funext j
  change f z j.succ = v z j
  rw [hf₁, hpz]

/-- Two nonzero functionals and a bilinear pairing of their kernels admit
simultaneously normalized coordinates. -/
theorem exists_binary_hyperplane_diagonal_coordinates
    {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W] {d k : ℕ}
    (hd : Module.finrank (ZMod 2) V = d + 1) (hk : Module.finrank (ZMod 2) W = k + 1)
    (a : V →ₗ[ZMod 2] ZMod 2) (t : W →ₗ[ZMod 2] ZMod 2)
    (ha : a ≠ 0) (ht : t ≠ 0) (c : a.ker →ₗ[ZMod 2] t.ker →ₗ[ZMod 2] ZMod 2) :
    ∃ r ≤ d, r ≤ k ∧
      ∃ (v : V ≃ₗ[ZMod 2] (Fin (d + 1) → ZMod 2))
        (w : W ≃ₗ[ZMod 2] (Fin (k + 1) → ZMod 2))
        (u : Fin d → a.ker) (s : Fin k → t.ker),
        (∀ x, v x 0 = a x) ∧ (∀ y, w y 0 = t y) ∧
        (∀ i, v (u i) = Pi.single i.succ 1) ∧
        (∀ j, w (s j) = Pi.single j.succ 1) ∧
        ∀ i j, c (u i) (s j) = if i.val = j.val ∧ i.val < r then 1 else 0 := by
  obtain ⟨r, hrd, hrk, _, b, e, hce⟩ := exists_diagonalCommutatorPairing_bases c
    (finrank_ker_of_nonzero_binary_functional hd a ha)
    (finrank_ker_of_nonzero_binary_functional hk t ht)
  obtain ⟨v, hv, hvt⟩ := exists_extension_of_binary_hyperplane_coordinates a ha b.equivFun
  obtain ⟨w, hw, hwt⟩ := exists_extension_of_binary_hyperplane_coordinates t ht e
  let s (j : Fin k) := e.symm (Pi.single j 1)
  refine ⟨r, hrd, hrk, v, w, b, s, hv, hw, ?_, ?_, ?_⟩
  · intro i
    funext m
    refine Fin.cases ?_ (fun j => ?_) m
    · rw [hv, LinearMap.mem_ker.mp (b i).property, Pi.single_eq_of_ne]
      exact (Fin.succ_ne_zero i).symm
    · change Fin.tail (v (b i)) j = _
      rw [hvt, Module.Basis.equivFun_self]
      simp only [Pi.single_apply, Fin.succ_inj, eq_comm]
  · intro j
    funext m
    refine Fin.cases ?_ (fun l => ?_) m
    · rw [hw, LinearMap.mem_ker.mp (s j).property, Pi.single_eq_of_ne]
      exact (Fin.succ_ne_zero j).symm
    · change Fin.tail (w (s j)) l = _
      rw [hwt, e.apply_symm_apply]
      simp only [Pi.single_apply, Fin.succ_inj]
  · intro i j
    rw [hce, e.apply_symm_apply]
    by_cases h : i.val < r
    · rw [diagonalCommutatorPairing, dite_eq_left h, LinearMap.proj_apply]
      simp only [Pi.single_apply, Fin.ext_iff, h, and_true, eq_comm]
    · simp [diagonalCommutatorPairing, h]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.exists_binary_hyperplane_diagonal_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.exists_binary_hyperplane_diagonal_coordinates
