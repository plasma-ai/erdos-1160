module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Dimension of the image of a mixed bracket of bounded breadth
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Module

variable {K V W Z : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]

omit [Module K V] in
/-- If first brackets span the middle layer and the mixed bracket satisfies
the Jacobi range condition, a uniform bound on its adjoint ranks bounds
the dimension of the whole output. -/
theorem finrank_le_three_mul_choose_of_additive_jacobi_breadth {b : ℕ} (M : V →+ (W →ₗ[K] Z))
    (D : V → V → W) (hD : Submodule.span K (Set.range (fun p : V × V => D p.1 p.2)) = ⊤)
    (hZ : (⨆ x, (M x).range) = ⊤) (hJac : ∀ x a b, M x (D a b) ∈ (M a).range ⊔ (M b).range)
    (hb : ∀ x, finrank K (M x).range ≤ b) : finrank K Z ≤ 3*(b+1).choose 2 := by
  classical
  induction b generalizing Z with
  | zero =>
    have hz (x : V) : (M x).range = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero (hb x))
    simp only [hz,iSup_bot] at hZ
    have hd := congrArg (fun p : Submodule K Z => finrank K p) hZ
    simpa using hd.ge
  | succ n ih =>
    by_cases hn : ∃ x a b, M x (D a b) ≠ 0
    case neg =>
      have hz (x : V) : M x = 0 := by
        apply LinearMap.ker_eq_top.mp
        rw [← hD]
        apply le_antisymm
        · exact fun _ _ => by rw [hD]; trivial
        · apply Submodule.span_le.mpr
          rintro _ ⟨⟨a,b⟩,rfl⟩
          exact not_ne_iff.mp fun h => hn ⟨x,a,b,h⟩
      simp only [hz,LinearMap.range_zero,iSup_bot] at hZ
      have hd := congrArg (fun p : Submodule K Z => finrank K p) hZ
      simp only [finrank_bot,finrank_top] at hd
      omega
    obtain ⟨x,a,b,hx⟩ := hn
    let I := (M x).range ⊔ ((M a).range ⊔ (M b).range)
    let Q : V →+ (W →ₗ[K] Z ⧸ I) :=
      { toFun := fun v => I.mkQ.comp (M v)
        map_zero' := by rw [map_zero,LinearMap.comp_zero]
        map_add' := fun x y => by rw [map_add,LinearMap.comp_add] }
    have hr (v : V) : (Q v).range = ((M v).range).map I.mkQ := LinearMap.range_comp _ _
    have hQ : (⨆ v, (Q v).range) = ⊤ := by
      simp only [hr,← Submodule.map_iSup,hZ,Submodule.map_top,Submodule.range_mkQ]
    have hJ (v u w : V) : Q v (D u w) ∈ (Q u).range ⊔ (Q w).range := by
      rw [hr,hr,← Submodule.map_sup]
      exact ⟨_,hJac v u w,rfl⟩
    have hkill (v : V) : M v (D a b) ∈ I :=
      (show (M a).range ⊔ (M b).range ≤ I from le_sup_right) (hJac v a b)
    have hxQ : Q x = 0 := by
      ext w
      apply (LinearMap.mem_ker.mp ?_ : I.mkQ (M x w) = 0)
      rw [Submodule.ker_mkQ]
      exact (show (M x).range ≤ I from le_sup_left) ⟨w,rfl⟩
    have hbound (v : V) : finrank K (Q v).range ≤ n := by
      by_contra! h
      have he : Q (v+x) = Q v := by rw [map_add,hxQ,add_zero]
      have hzero (y : V) (hy : Q y = Q v) : M y (D a b) = 0 := by
        have hj : finrank K (M y).range ≤ finrank K (((M y).range).map I.mkQ) := by
          rw [← hr,hy]
          exact (hb y).trans h
        have hd := Submodule.disjoint_ker_of_finrank_le I.mkQ hj
        rw [Submodule.ker_mkQ] at hd
        exact Submodule.disjoint_def.mp hd _ ⟨D a b,rfl⟩ (hkill y)
      have hv := hzero v rfl
      have hvx := hzero (v+x) he
      rw [map_add,LinearMap.add_apply,hv,zero_add] at hvx
      exact hx hvx
    have hquot := ih Q hQ hJ hbound
    have ha := Submodule.finrank_add_le_finrank_add_finrank (M a).range (M b).range
    have hi := Submodule.finrank_add_le_finrank_add_finrank (M x).range ((M a).range ⊔ (M b).range)
    have hI : finrank K I ≤ 3*(n+1) := by
      dsimp only [I]
      have hx := hb x
      have ha' := hb a
      have hb' := hb b
      omega
    have ht := I.finrank_quotient_add_finrank
    rw [Nat.choose_succ_succ' (n+1) 1,Nat.choose_one_right]
    change finrank K Z ≤ 3*((n+1)+(n+1).choose 2)
    omega


/-- The dimension bound for a mixed action linear in its first variable. -/
theorem finrank_le_three_mul_choose_of_jacobi_breadth {b : ℕ} (M : V →ₗ[K] W →ₗ[K] Z)
    (D : V → V → W) (hD : Submodule.span K (Set.range (fun p : V × V => D p.1 p.2)) = ⊤)
    (hZ : (⨆ x, (M x).range) = ⊤) (hJac : ∀ x a b, M x (D a b) ∈ (M a).range ⊔ (M b).range)
    (hb : ∀ x, finrank K (M x).range ≤ b) : finrank K Z ≤ 3*(b+1).choose 2 :=
  finrank_le_three_mul_choose_of_additive_jacobi_breadth M.toAddMonoidHom D hD hZ hJac hb

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.finrank_le_three_mul_choose_of_jacobi_breadth' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.finrank_le_three_mul_choose_of_jacobi_breadth
