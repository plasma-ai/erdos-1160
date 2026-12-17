module

public import Erdos1160.ElementaryTwoActions
import Erdos1160.OrderHundredQuarticActions

/-!
# Elementary abelian complement actions at order two hundred

Three involutions determine the action of the complement of order eight.
The first can be put into one of three conjugacy classes, leaving at most
thirty-two choices for each of the other two.
-/

@[expose] public section

open Module

namespace Erdos1160

private abbrev Complement := Multiplicative (Fin 3 → ZMod 2)
private abbrev Plane := ZMod 5 × ZMod 5
private abbrev Kernel := Multiplicative Plane
private abbrev Action := Complement →* MulAut Kernel
private abbrev Involution := {a : MulAut Kernel // a ^ 2 = 1}

private def generator (i : Fin 3) : Complement :=
  Multiplicative.ofAdd fun j => if j = i then 1 else 0

private theorem action_ext {φ ψ : Action} (h : ∀ i, φ (generator i) = ψ (generator i)) :
    φ = ψ := by
  have hcases : ∀ a : Complement,
      a = 1 ∨ a = generator 0 ∨ a = generator 1 ∨ a = generator 2 ∨
      a = generator 0 * generator 1 ∨ a = generator 0 * generator 2 ∨
      a = generator 1 * generator 2 ∨ a = generator 0 * generator 1 * generator 2 := by
    decide +kernel
  apply MonoidHom.ext
  intro a
  rcases hcases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [map_one, map_mul, h]

private def value (φ : Action) (i : Fin 3) : Involution :=
  ⟨φ (generator i), by
    rw [← map_pow, show ∀ i, generator i ^ 2 = 1 by decide +kernel, map_one]⟩

private noncomputable def linear (a : Involution) : Plane ≃ₗ[ZMod 5] Plane :=
  let e : Plane ≃+ Plane := a.1.toAdditive
  LinearEquiv.ofBijective (e.toAddMonoidHom.toZModLinearMap 5) e.bijective

private theorem linear_involutive (a : Involution) : Function.Involutive (linear a) := by
  intro v
  have hv : a.1 (a.1 (Multiplicative.ofAdd v)) = Multiplicative.ofAdd v := by
    simpa only [pow_two, MulAut.mul_apply, MulAut.one_apply] using
      congrArg (fun t : MulAut Kernel => t (Multiplicative.ofAdd v)) a.2
  exact congrArg Multiplicative.toAdd hv

private theorem representatives :
    ∃ rep : (Fin 3 × Fin 32 × Fin 32) → Action,
      ∀ φ : Action, ∃ i, Nonempty (Kernel ⋊[φ] Complement ≃* Kernel ⋊[rep i] Complement) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let index (a : Involution) : Fin 3 :=
    ⟨finrank (ZMod 5) (End.eigenspace (linear a).toLinearMap 1), Nat.lt_succ_of_le (by
      have h := (End.eigenspace (linear a).toLinearMap 1).finrank_le
      simpa [Plane, finrank_prod] using h)⟩
  let representative (i : Fin 3) : Involution :=
    if h : ∃ a, index a = i then h.choose else ⟨1, by simp⟩
  have hnormalize (φ : Action) : ∃ ψ : Action, ∃ i : Fin 3,
      value ψ 0 = representative i ∧ Nonempty (Kernel ⋊[φ] Complement ≃* Kernel ⋊[ψ] Complement) := by
    let i := index (value φ 0)
    have hwitness : ∃ a, index a = i := ⟨value φ 0, rfl⟩
    have hindex : index (representative i) = i := by
      simpa only [representative, dite_eq_left hwitness] using hwitness.choose_spec
    obtain ⟨u, hu⟩ := exists_intertwiner_of_involutive_of_finrank_fixed_eq
      (by decide : (2 : ZMod 5) ≠ 0) (linear_involutive (value φ 0))
      (linear_involutive (representative i)) (congrArg Fin.val hindex.symm)
    let e : MulAut Kernel := u.toAddEquiv.toMultiplicative
    let ψ : Action := MonoidHom.comp (MulAut.congr e) (φ.comp (MulEquiv.refl Complement).symm)
    refine ⟨ψ, i, ?_, ⟨SemidirectProduct.congr' e (MulEquiv.refl Complement)⟩⟩
    apply Subtype.ext
    apply MulEquiv.ext
    intro a
    change e (φ (generator 0) (e.symm a)) = (representative i).1 a
    have ha := congrArg Multiplicative.ofAdd (hu (Multiplicative.toAdd (e.symm a)))
    exact ha.trans (congrArg (representative i).1 (e.apply_symm_apply a))
  let : Finite (MulAut Kernel) := Finite.of_injective (fun a : MulAut Kernel => (a : Kernel → Kernel))
    DFunLike.coe_injective
  let encode : Involution ↪ Fin 32 := (Finite.equivFin Involution).toEmbedding.trans
    (Fin.castLEEmb card_involutions_elementary_five_plane_le)
  let model (key : Fin 3 × Fin 32 × Fin 32) : Action :=
    if h : ∃ ψ : Action, value ψ 0 = representative key.1 ∧
        encode (value ψ 1) = key.2.1 ∧ encode (value ψ 2) = key.2.2 then h.choose else 1
  refine ⟨model, fun φ => ?_⟩
  obtain ⟨ψ, i, hi, ⟨iso⟩⟩ := hnormalize φ
  let key : Fin 3 × Fin 32 × Fin 32 := (i, encode (value ψ 1), encode (value ψ 2))
  have hexists : ∃ ψ' : Action, value ψ' 0 = representative key.1 ∧
      encode (value ψ' 1) = key.2.1 ∧ encode (value ψ' 2) = key.2.2 := ⟨ψ, hi, rfl, rfl⟩
  have hmodel : model key = ψ := by
    dsimp only [model]
    rw [dite_eq_left hexists]
    have h₀ : value hexists.choose 0 = value ψ 0 := hexists.choose_spec.1.trans hi.symm
    have h₁ : value hexists.choose 1 = value ψ 1 := encode.injective hexists.choose_spec.2.1
    have h₂ : value hexists.choose 2 = value ψ 2 := encode.injective hexists.choose_spec.2.2
    apply action_ext
    intro j
    fin_cases j
    · exact congrArg Subtype.val h₀
    · exact congrArg Subtype.val h₁
    · exact congrArg Subtype.val h₂
  exact ⟨key, hmodel.symm ▸ ⟨iso⟩⟩

/-- There are at most 3072 semidirect product types with this complement and kernel. -/
theorem exists_representatives_order_eight_elementary_five_plane_actions :
    let C := Multiplicative (Fin 3 → ZMod 2)
    let K := Multiplicative (ZMod 5 × ZMod 5)
    ∃ rep : Fin 3072 → (C →* MulAut K), ∀ φ : C →* MulAut K, ∃ i,
      Nonempty (K ⋊[φ] C ≃* K ⋊[rep i] C) := by
  obtain ⟨rep, hrep⟩ := representatives
  let encode : Fin 3 × Fin 32 × Fin 32 ≃ Fin 3072 :=
    (Equiv.prodCongr (Equiv.refl (Fin 3)) finProdFinEquiv).trans finProdFinEquiv
  refine ⟨rep ∘ encode.symm, fun φ => ?_⟩
  obtain ⟨key, hkey⟩ := hrep φ
  refine ⟨encode key, ?_⟩
  change Nonempty (Kernel ⋊[φ] Complement ≃* Kernel ⋊[rep (encode.symm (encode key))] Complement)
  rw [encode.symm_apply_apply]
  exact hkey

end Erdos1160

/-- info: 'Erdos1160.exists_representatives_order_eight_elementary_five_plane_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_representatives_order_eight_elementary_five_plane_actions
