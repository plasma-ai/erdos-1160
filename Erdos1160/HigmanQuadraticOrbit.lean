module

public import Erdos1160.HigmanGroup
import Mathlib.Tactic.Abel

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

variable {d k : ℕ}

private theorem addMonoidHom_ext_of_unit {W : Type*} [AddCommMonoid W]
    {f g : (Fin d → ZMod 2) →+ W}
    (h : ∀ i, f (Pi.single i 1) = g (Pi.single i 1)) : f = g := by
  refine AddMonoidHom.functions_ext _ _ _ fun i a => ?_
  rcases zmod_two_cases a with rfl | rfl
  · simp
  · exact h i

private theorem binary_sum_self (x : Fin k → ZMod 2) : x + x = 0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

/-- Matching quadratic maps give isomorphic groups. The upper triangular part of the
alternating multiplication defect gives the required change of central coordinates. -/
theorem nonempty_mulEquiv_of_quad_equiv {b b' : Idx d → Fin k → ZMod 2}
    (A : (Fin d → ZMod 2) ≃+ (Fin d → ZMod 2))
    (B : (Fin k → ZMod 2) ≃+ (Fin k → ZMod 2))
    (h : ∀ v, B (quad b v) = quad b' (A v)) : Nonempty (HG b ≃* HG b') := by
  let V := Fin d → ZMod 2
  let W := Fin k → ZMod 2
  let D (v w : V) : W := B (beta b v w) - beta b' (A v) (A w)
  have hDiag (v : V) : D v v = 0 := sub_eq_zero.mpr (h v)
  have hLeft (v w u : V) : D (v + w) u = D v u + D w u := by
    dsimp only [D]
    rw [beta_add_left b v w u, map_add B, map_add A, beta_add_left b']
    abel
  have hRight (v w u : V) : D v (w + u) = D v w + D v u := by
    dsimp only [D]
    rw [beta_add_right b v w u, map_add B, map_add A, beta_add_right b']
    abel
  have hSymm (v w : V) : D v w = D w v := by
    have hz := hDiag (v + w)
    rw [hLeft, hRight, hRight, hDiag v, hDiag w, zero_add, add_zero] at hz
    calc
      D v w = D v w + (D w v + D w v) := by rw [binary_sum_self, add_zero]
      _ = D w v := by rw [← add_assoc, hz, zero_add]
  let u (i : Fin d) : V := Pi.single i 1
  let c (p : Idx d) : W := if p.1.1 < p.1.2 then D (u p.1.1) (u p.1.2) else 0
  have hUnit (i j : Fin d) : D (u i) (u j) = beta c (u i) (u j) + beta c (u j) (u i) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [u, beta_single, c, hij, hij.le, not_le.mpr hij]
    · simp [u, beta_single, c, hDiag]
    · rw [hSymm (u i) (u j)]
      simp [u, beta_single, c, hji, hji.le, not_le.mpr hji]
  let Ld (v : V) : V →+ W := AddMonoidHom.mk' (D v) (hRight v)
  let Lc (v : V) : V →+ W := AddMonoidHom.mk' (fun w => beta c v w + beta c w v) (by
    intro w u
    rw [beta_add_right c v w u, beta_add_left c w u v]
    abel)
  let Fd : V →+ V →+ W := AddMonoidHom.mk' Ld (by
    intro v w
    apply AddMonoidHom.ext
    intro u
    exact hLeft v w u)
  let Fc : V →+ V →+ W := AddMonoidHom.mk' Lc (by
    intro v w
    apply AddMonoidHom.ext
    intro u
    change beta c (v + w) u + beta c u (v + w) =
      (beta c v u + beta c u v) + (beta c w u + beta c u w)
    rw [beta_add_left c v w u, beta_add_right c u v w]
    abel)
  have hEq : Fd = Fc := addMonoidHom_ext_of_unit fun i =>
    addMonoidHom_ext_of_unit (hUnit i)
  have hDefect (v w : V) : D v w = beta c v w + beta c w v :=
    congrArg (fun F : V →+ V →+ W => F v w) hEq
  have hCorrection (v w : V) : quad c (v + w) = quad c v + quad c w + D v w := by
    rw [quad_add, hDefect]
    abel
  refine ⟨{
    toFun := fun x => ⟨A x.v, B x.w - quad c x.v⟩
    invFun := fun y => ⟨A.symm y.v, B.symm (y.w + quad c (A.symm y.v))⟩
    left_inv := fun x => HG.ext (by simp) (by simp)
    right_inv := fun y => HG.ext (by simp) (by simp)
    map_mul' := ?_ }⟩
  intro x y
  apply HG.ext
  · simp [mul_v]
  · simp only [mul_w, mul_v, map_add, hCorrection, D]
    abel

/-- For spanning families, the isomorphism relation is exactly equivalence of the
quadratic maps under additive changes of both coordinate spaces. -/
theorem nonempty_mulEquiv_iff_quad_equiv {b b' : Idx d → Fin k → ZMod 2}
    (hb : Spans b) (hb' : Spans b') :
    Nonempty (HG b ≃* HG b') ↔
      ∃ (A : (Fin d → ZMod 2) ≃+ (Fin d → ZMod 2)) (B : (Fin k → ZMod 2) ≃+ (Fin k → ZMod 2)),
        ∀ v, B (quad b v) = quad b' (A v) := by
  constructor
  · rintro ⟨e⟩
    exact exists_aut_of_mulEquiv b hb hb' e
  · rintro ⟨A, B, h⟩
    exact nonempty_mulEquiv_of_quad_equiv A B h

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.nonempty_mulEquiv_iff_quad_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.nonempty_mulEquiv_iff_quad_equiv
