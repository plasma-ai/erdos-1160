module

public import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi

/-!
# Binary quotient coordinates at rank five

A linear section splits off the two active coordinates of a binary
surjection. A basis of the kernel supplies the three passive coordinates.
-/

@[expose] public section

namespace Erdos1160

/-- A surjective binary quotient of rank two is the first two coordinates
after an invertible change of coordinates at rank five. -/
theorem exists_rank_five_binary_two_coordinate_equiv
    (φ : Multiplicative (Fin 5 → ZMod 2) →* Multiplicative (ZMod 2 × ZMod 2))
    (hφ : Function.Surjective φ) :
    ∃ e : Multiplicative (Fin 5 → ZMod 2) ≃* Multiplicative (Fin 5 → ZMod 2),
      ∀ v : Fin 5 → ZMod 2, φ (e (Multiplicative.ofAdd v)) = Multiplicative.ofAdd (v 0, v 1) := by
  let F := ZMod 2
  let V := Fin 5 → F
  let W := F × F
  let f : V →ₗ[F] W := (AddMonoidHom.toMultiplicative.symm φ).toZModLinearMap 2
  have hf : Function.Surjective f := by
    intro w
    obtain ⟨v, hv⟩ := hφ (Multiplicative.ofAdd w)
    exact ⟨Multiplicative.toAdd v, congrArg Multiplicative.toAdd hv⟩
  have hrange := LinearMap.range_eq_top.mpr hf
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective hrange
  have hsection (w : W) : f (s w) = w := DFunLike.congr_fun hs w
  have hdim : Module.finrank F f.ker = 3 := by
    have h := f.finrank_range_add_finrank_ker
    rw [hrange, finrank_top, Module.finrank_prod, Module.finrank_self,
      Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  let b := Module.finBasisOfFinrankEq F f.ker hdim
  let join : W × f.ker →ₗ[F] V := s.coprod f.ker.subtype
  let residual : V →ₗ[F] f.ker :=
    (LinearMap.id - s.comp f).codRestrict f.ker fun v => by
      change f (v - s (f v)) = 0
      rw [map_sub, hsection, sub_self]
  let split : V →ₗ[F] W × f.ker := f.prod residual
  have hjoin (z : W × f.ker) : f (join z) = z.1 := by
    change f (s z.1 + z.2) = z.1
    rw [map_add, hsection, LinearMap.mem_ker.mp z.2.property, add_zero]
  have hjs : join.comp split = LinearMap.id := by
    apply LinearMap.ext
    intro v
    change s (f v) + (v - s (f v)) = v
    rw [add_comm, sub_add_cancel]
  have hsj : split.comp join = LinearMap.id := by
    apply LinearMap.ext
    intro z
    refine Prod.ext (hjoin z) (Subtype.ext ?_)
    change join z - s (f (join z)) = (z.2 : V)
    rw [hjoin]
    exact add_sub_cancel_left _ _
  let splitEquiv : (W × f.ker) ≃ₗ[F] V := LinearEquiv.ofLinearMap join split hjs hsj
  let coords : V ≃ₗ[F] W × (Fin 3 → F) :=
    (LinearEquiv.piCongrLeft' F (fun _ : Fin 5 => F) (finSumFinEquiv (m := 2) (n := 3)).symm).trans
      ((LinearEquiv.sumArrowLequivProdArrow (Fin 2) (Fin 3) F F).trans
        ((LinearEquiv.finTwoArrow F F).prodCongr (LinearEquiv.refl F _)))
  let L := (coords.trans ((LinearEquiv.refl F W).prodCongr b.equivFun.symm)).trans splitEquiv
  refine ⟨L.toAddEquiv.toMultiplicative, fun v => congrArg Multiplicative.ofAdd ?_⟩
  change f (L v) = (v 0, v 1)
  exact hjoin _

end Erdos1160

/-- info: 'Erdos1160.exists_rank_five_binary_two_coordinate_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_rank_five_binary_two_coordinate_equiv
