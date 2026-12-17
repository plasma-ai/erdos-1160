module

public import Erdos1160.PrimeExtensionRelatorCode
import all Erdos1160.PrimeExtensionRelatorCode
import all Erdos1160.NonabelianExtensionTransfer

/-! # Central coordinates for triangular extension relators -/

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Erdos1160.PrimePresentation

/-- The coordinate of a kernel element relative to a fixed representative of its inner automorphism. -/
noncomputable def centerDigit {N : Type*} [Group N] (x : N) : center N := by
  classical
  let a := Function.invFun (MulAut.conj : N → MulAut N) (MulAut.conj x)
  have ha : MulAut.conj a = MulAut.conj x := Function.invFun_eq ⟨x,rfl⟩
  have h : MulAut.conj (a⁻¹*x) = 1 := by rw [map_mul,map_inv,ha,inv_mul_cancel]
  refine ⟨a⁻¹*x,mem_center_iff.mpr fun y => ?_⟩
  have hh := DFunLike.congr_fun h y
  change (a⁻¹*x)*y*(a⁻¹*x)⁻¹ = y at hh
  exact (mul_inv_eq_iff_eq_mul.mp hh).symm

theorem eq_of_conj_of_centerDigit {N : Type*} [Group N] {x y : N}
    (h : MulAut.conj x = MulAut.conj y) (hd : centerDigit x = centerDigit y) : x = y := by
  have he := congrArg Subtype.val hd
  change (Function.invFun (MulAut.conj : N → MulAut N) (MulAut.conj x))⁻¹*x =
    (Function.invFun (MulAut.conj : N → MulAut N) (MulAut.conj y))⁻¹*y at he
  rw [h] at he
  exact mul_left_cancel he

/-- Replace each defect by its central coordinate. -/
noncomputable def centralRelatorCode {N : Type*} [Group N] {n : ℕ} (C : ExtensionRelatorCode N n) :
    ExtensionRelatorCode (center N) n := fun j =>
  (centerDigit (C j).1,fun i => centerDigit ((C j).2 i))

/-- The actions on the generator lifts recover the inner automorphisms of both triangular
defects. Their central coordinates then recover the full defects. -/
theorem extensionRelatorCode_eq_of_central {N E E' Q : Type*} [Group N] [Group E] [Group E']
    [Group Q] {p n : ℕ} {t : TriangularTuple p n Q} (c : PrimeRelatorWords t)
    (S : GroupExtension N E Q) (T : GroupExtension N E' Q) (x : Fin n → E) (y : Fin n → E')
    (hx : ∀ j, S.rightHom (x j) = t.generator j) (hy : ∀ j, T.rightHom (y j) = t.generator j)
    (hact : ∀ j, S.conjAct (x j) = T.conjAct (y j))
    (hc : centralRelatorCode (extensionRelatorCode c S x) = centralRelatorCode (extensionRelatorCode c T y)) :
    extensionRelatorCode c S x = extensionRelatorCode c T y := by
  have ha : S.conjAct ∘ x = T.conjAct ∘ y := funext hact
  funext j
  apply Prod.ext
  · apply eq_of_conj_of_centerDigit _ (congrArg Prod.fst (congrFun hc j))
    have h1 := congrArg S.conjAct (extensionRelatorCode_power c S x hx j)
    have h2 := congrArg T.conjAct (extensionRelatorCode_power c T y hy j)
    simp only [map_mul,map_pow,map_prefixWord,GroupExtension.Section.conjAct_inl_eq_conj] at h1 h2
    rw [ha,hact] at h1
    exact mul_right_cancel (h1.trans h2.symm)
  · funext i
    apply eq_of_conj_of_centerDigit _ (congrFun (congrArg Prod.snd (congrFun hc j)) i)
    have h1 := congrArg S.conjAct (extensionRelatorCode_commutator c S x hx j i)
    have h2 := congrArg T.conjAct (extensionRelatorCode_commutator c T y hy j i)
    simp only [map_mul,map_commutatorElement,map_prefixWord,GroupExtension.Section.conjAct_inl_eq_conj] at h1 h2
    simp only [ha,hact] at h1
    exact mul_right_cancel (h1.trans h2.symm)

end Erdos1160.PrimePresentation

/-- info: 'Erdos1160.PrimePresentation.extensionRelatorCode_eq_of_central' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.PrimePresentation.extensionRelatorCode_eq_of_central
