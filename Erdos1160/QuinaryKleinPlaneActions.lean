module

public import Erdos1160.QuinaryColumns
public import Erdos1160.QuinaryDiagonalSearch
public import Erdos1160.QuinaryKleinSignActions

/-!
# Klein four actions on the quinary plane

The commuting involutions for the two generators share an eigenbasis.
In that basis the action is a pair of sign characters.
-/

@[expose] public section

namespace Erdos1160

section

local notation "Klein" => Multiplicative (ZMod 2 × ZMod 2)
local notation "V" => Multiplicative QuinaryPlane
local notation "Action" => Klein →* MulAut V

private def genX : Klein := Multiplicative.ofAdd (1, 0)

private def genY : Klein := Multiplicative.ofAdd (0, 1)

private theorem genX_sq : genX * genX = 1 := by decide +kernel

private theorem genY_sq : genY * genY = 1 := by decide +kernel

private theorem gen_comm : genX * genY = genY * genX := by decide +kernel

private theorem klein_cases :
    ∀ g : Klein, g = 1 ∨ g = genX ∨ g = genY ∨ g = genX * genY := by
  decide +kernel

private def linear (a : MulAut V) : QuinaryPlane →ₗ[ZMod 5] QuinaryPlane :=
  let f : QuinaryPlane →+ QuinaryPlane := a.toAdditive.toAddMonoidHom
  f.toZModLinearMap 5

private def columns (a : MulAut V) : QuinaryColumns :=
  (linear a (1, 0), linear a (0, 1))

private theorem linear_apply_columns (a : MulAut V) (v : QuinaryPlane) :
    linear a v = quinaryColumnsApply (columns a) v := by
  change linear a v = v.1 • linear a (1, 0) + v.2 • linear a (0, 1)
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  apply Prod.ext <;> simp

private theorem columns_mul (a b : MulAut V) :
    columns (a * b) =
      (quinaryColumnsApply (columns a) (columns b).1,
        quinaryColumnsApply (columns a) (columns b).2) := by
  apply Prod.ext
  · change linear a (linear b (1, 0)) = _
    exact linear_apply_columns a _
  · change linear a (linear b (0, 1)) = _
    exact linear_apply_columns a _

private theorem equiv_sign_action (φ : Action) :
    ∃ a b : ZMod 2 × ZMod 2,
      Nonempty ((V ⋊[φ] Klein) ≃* (V ⋊[quinaryKleinSignAction a b] Klein)) := by
  have hxx : φ genX * φ genX = 1 := by rw [← map_mul, genX_sq, map_one]
  have hyy : φ genY * φ genY = 1 := by rw [← map_mul, genY_sq, map_one]
  have hxy : φ genX * φ genY = φ genY * φ genX := by rw [← map_mul, ← map_mul, gen_comm]
  obtain ⟨s, a₀, a₁, b₀, b₁, hs, hxa, hxb, hya, hyb⟩ :=
    exists_quinary_simultaneous_eigenvectors (columns (φ genX)) (columns (φ genY))
      ((columns_mul _ _).symm.trans (congrArg columns hxx))
      ((columns_mul _ _).symm.trans (congrArg columns hyy))
      ((columns_mul _ _).symm.trans ((congrArg columns hxy).trans (columns_mul _ _)))
  let e : MulAut V := quinaryColumnsMulAut s hs
  let ψ : Action := quinaryKleinSignAction (a₀, b₀) (a₁, b₁)
  have he (v : QuinaryPlane) :
      e (Multiplicative.ofAdd v) = Multiplicative.ofAdd (v.1 • s.1 + v.2 • s.2) :=
    Multiplicative.toAdd.injective (quinaryColumnsMulAut_apply s hs v)
  let sign (u : ZMod 2) : ZMod 5 := if u = 0 then 1 else -1
  have hintertwines (g : Klein) (u v : ZMod 2)
      (hu : quinaryColumnsApply (columns (φ g)) s.1 = sign u • s.1)
      (hv : quinaryColumnsApply (columns (φ g)) s.2 = sign v • s.2)
      (hψ : ∀ t : QuinaryPlane, (ψ g (Multiplicative.ofAdd t)).toAdd =
        (sign u * t.1, sign v * t.2)) :
      ∀ t : V, e (ψ g t) = φ g (e t) := by
    intro t
    let t' := t.toAdd
    change e (ψ g (Multiplicative.ofAdd t')) = φ g (e (Multiplicative.ofAdd t'))
    have hψ' : ψ g (Multiplicative.ofAdd t') =
        Multiplicative.ofAdd (sign u * t'.1, sign v * t'.2) :=
      Multiplicative.toAdd.injective (hψ t')
    rw [hψ', he, he]
    apply Multiplicative.toAdd.injective
    change (sign u * t'.1) • s.1 + (sign v * t'.2) • s.2 =
      linear (φ g) (t'.1 • s.1 + t'.2 • s.2)
    rw [map_add, map_smul, map_smul, linear_apply_columns _ s.1, linear_apply_columns _ s.2, hu, hv]
    simp only [smul_smul]
    rw [mul_comm (sign u) t'.1, mul_comm (sign v) t'.2]
  have hx : ∀ t, e (ψ genX t) = φ genX (e t) := by
    refine hintertwines genX a₀ a₁ hxa hxb ?_
    intro t
    rw [show ψ = quinaryKleinSignAction (a₀, b₀) (a₁, b₁) from rfl, quinaryKleinSignAction_apply]
    change (quinaryKleinSign (a₀, b₀) (1, 0) * t.1, quinaryKleinSign (a₁, b₁) (1, 0) * t.2) = _
    simp [quinaryKleinSign, sign]
  have hy : ∀ t, e (ψ genY t) = φ genY (e t) := by
    refine hintertwines genY b₀ b₁ hya hyb ?_
    intro t
    rw [show ψ = quinaryKleinSignAction (a₀, b₀) (a₁, b₁) from rfl, quinaryKleinSignAction_apply]
    change (quinaryKleinSign (a₀, b₀) (0, 1) * t.1, quinaryKleinSign (a₁, b₁) (0, 1) * t.2) = _
    simp [quinaryKleinSign, sign]
  refine ⟨(a₀, b₀), (a₁, b₁),
    ⟨(SemidirectProduct.congr (φ₁ := ψ) (φ₂ := φ) e (MulEquiv.refl Klein) ?_).symm⟩⟩
  intro g
  apply MulEquiv.ext
  intro t
  change e (ψ g t) = φ g (e t)
  rcases klein_cases g with rfl | rfl | rfl | rfl
  · simp
  · exact hx t
  · exact hy t
  · simp only [map_mul, MulAut.mul_apply, hx, hy]

end

/-- Four semidirect product models cover every Klein four action on the quinary plane. -/
theorem exists_representatives_quinary_plane_klein_four_actions :
    let K := Multiplicative (ZMod 2 × ZMod 2)
    let V := Multiplicative (ZMod 5 × ZMod 5)
    ∃ rep : Fin 4 → (K →* MulAut V), ∀ φ : K →* MulAut V, ∃ i,
      Nonempty (V ⋊[φ] K ≃* V ⋊[rep i] K) := by
  obtain ⟨rep, hrep⟩ := exists_representatives_quinary_klein_sign_actions
  refine ⟨rep, fun φ => ?_⟩
  obtain ⟨a, b, ⟨e⟩⟩ := equiv_sign_action φ
  obtain ⟨i, ⟨f⟩⟩ := hrep a b
  exact ⟨i, ⟨e.trans f⟩⟩

end Erdos1160

/--
info: 'Erdos1160.exists_representatives_quinary_plane_klein_four_actions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_representatives_quinary_plane_klein_four_actions
