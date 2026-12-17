module

public import Erdos1160.ElementaryTwoActions
import Erdos1160.OrderHundredQuarticActions

@[expose] public section

namespace Erdos1160

open Module

private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)
private abbrev Plane := ZMod 5 × ZMod 5
private abbrev E := Multiplicative Plane
private abbrev Action := Klein →* MulAut E
private abbrev Involutions := {a : MulAut E // a ^ 2 = 1}

private def x : Klein := Multiplicative.ofAdd ((1 : ZMod 2), 0)
private def y : Klein := Multiplicative.ofAdd ((0 : ZMod 2), 1)

private theorem actions_ext {φ ψ : Action} (hx : φ x = ψ x) (hy : φ y = ψ y) : φ = ψ := by
  have hcases : ∀ z : Klein, z = 1 ∨ z = x ∨ z = y ∨ z = x * y := by decide +kernel
  apply MonoidHom.ext
  intro z
  rcases hcases z with rfl | rfl | rfl | rfl
  · rw [map_one, map_one]
  · exact hx
  · exact hy
  · rw [map_mul, map_mul, hx, hy]

private def first (φ : Action) : Involutions :=
  ⟨φ x, by rw [← map_pow, show x ^ 2 = 1 by decide +kernel, map_one]⟩

private def second (φ : Action) : Involutions :=
  ⟨φ y, by rw [← map_pow, show y ^ 2 = 1 by decide +kernel, map_one]⟩

private noncomputable def linear (a : Involutions) : Plane ≃ₗ[ZMod 5] Plane :=
  let e : Plane ≃+ Plane := a.1.toAdditive
  LinearEquiv.ofBijective (e.toAddMonoidHom.toZModLinearMap 5) e.bijective

private theorem linear_involutive (a : Involutions) : Function.Involutive (linear a) := by
  intro v
  have hv : a.1 (a.1 (Multiplicative.ofAdd v)) = Multiplicative.ofAdd v := by
    simpa only [pow_two, MulAut.mul_apply, MulAut.one_apply] using
      congrArg (fun t : MulAut E => t (Multiplicative.ofAdd v)) a.2
  exact congrArg Multiplicative.toAdd hv

private theorem exists_representatives_of_card_involutions_le
    (hc : Nat.card Involutions ≤ 32) :
    ∃ rep : Fin 96 → Action, ∀ φ : Action, ∃ i, Nonempty (E ⋊[φ] Klein ≃* E ⋊[rep i] Klein) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let index (a : Involutions) : Fin 3 :=
    ⟨finrank (ZMod 5) (End.eigenspace (linear a).toLinearMap 1), Nat.lt_succ_of_le (by
      have h := (End.eigenspace (linear a).toLinearMap 1).finrank_le
      simpa [Plane, finrank_prod] using h)⟩
  let representative (i : Fin 3) : Involutions :=
    if h : ∃ a, index a = i then h.choose else ⟨1, by simp⟩
  have hnormalize (φ : Action) : ∃ ψ : Action, ∃ i : Fin 3,
      first ψ = representative i ∧ Nonempty (E ⋊[φ] Klein ≃* E ⋊[ψ] Klein) := by
    let i := index (first φ)
    have hwitness : ∃ a, index a = i := ⟨first φ, rfl⟩
    have hindex : index (representative i) = i := by
      simpa only [representative, dite_eq_left hwitness] using hwitness.choose_spec
    obtain ⟨u, hu⟩ := exists_intertwiner_of_involutive_of_finrank_fixed_eq
      (by decide : (2 : ZMod 5) ≠ 0) (linear_involutive (first φ))
      (linear_involutive (representative i)) (congrArg Fin.val hindex.symm)
    let e : MulAut E := u.toAddEquiv.toMultiplicative
    let ψ : Action := MonoidHom.comp (MulAut.congr e) (φ.comp (MulEquiv.refl Klein).symm)
    refine ⟨ψ, i, ?_, ⟨SemidirectProduct.congr' e (MulEquiv.refl Klein)⟩⟩
    apply Subtype.ext
    apply MulEquiv.ext
    intro z
    change e (φ x (e.symm z)) = (representative i).1 z
    have hz := congrArg Multiplicative.ofAdd (hu (Multiplicative.toAdd (e.symm z)))
    exact hz.trans (congrArg (representative i).1 (e.apply_symm_apply z))
  let : Finite (MulAut E) := Finite.of_injective (fun a : MulAut E => (a : E → E))
    DFunLike.coe_injective
  let encode : Involutions ↪ Fin 32 :=
    (Finite.equivFin Involutions).toEmbedding.trans (Fin.castLEEmb hc)
  let model (pair : Fin 3 × Fin 32) : Action :=
    if h : ∃ ψ : Action, first ψ = representative pair.1 ∧ encode (second ψ) = pair.2 then
      h.choose else 1
  let encodePair : Fin 3 × Fin 32 ≃ Fin 96 := finProdFinEquiv
  let rep : Fin 96 → Action := model ∘ encodePair.symm
  refine ⟨rep, fun φ => ?_⟩
  obtain ⟨ψ, i, hi, ⟨iso⟩⟩ := hnormalize φ
  let pair : Fin 3 × Fin 32 := (i, encode (second ψ))
  have hexists : ∃ ψ' : Action, first ψ' = representative pair.1 ∧ encode (second ψ') = pair.2 :=
    ⟨ψ, hi, rfl⟩
  have hmodel : model pair = ψ := by
    dsimp only [model]
    rw [dite_eq_left hexists]
    have hfirst : first hexists.choose = first ψ := hexists.choose_spec.1.trans hi.symm
    have hsecond : second hexists.choose = second ψ := encode.injective hexists.choose_spec.2
    exact actions_ext (congrArg Subtype.val hfirst) (congrArg Subtype.val hsecond)
  have hrep : rep (encodePair pair) = ψ := by
    change model (encodePair.symm (encodePair pair)) = ψ
    rw [encodePair.symm_apply_apply, hmodel]
  exact ⟨encodePair pair, hrep.symm ▸ ⟨iso⟩⟩

/-- At most ninety-six semidirect product types arise from a Klein four action on
the two-dimensional elementary abelian group of exponent five. -/
theorem exists_representatives_plane_five_klein_actions :
    let K := Multiplicative (ZMod 2 × ZMod 2)
    let V := Multiplicative (ZMod 5 × ZMod 5)
    ∃ rep : Fin 96 → (K →* MulAut V), ∀ φ : K →* MulAut V, ∃ i,
      Nonempty (V ⋊[φ] K ≃* V ⋊[rep i] K) :=
  exists_representatives_of_card_involutions_le card_involutions_elementary_five_plane_le

end Erdos1160

/-- info: 'Erdos1160.exists_representatives_plane_five_klein_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_representatives_plane_five_klein_actions
