module

public import Erdos1160.OrderOneHundredEightSharpNormal
import Erdos1160.KleinFourBasisChanges
import all Erdos1160.OrderOneHundredEightActions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

private theorem conjugate_action_chart_of_codes {H A K : Type*} [Group H] [Group A]
    {k : ℕ} (encode : (H →* A) → K) (hencode : Function.Injective encode)
    (X : Finset K) (hX : X.card ≤ k)
    (hcover : ∀ φ : H →* A, ∃ (a : A) (u : MulAut H),
      encode ((MulAut.conj a).toMonoidHom.comp (φ.comp u.toMonoidHom)) ∈ X) :
    HasConjugateActionChart H A k := by
  classical
  let e : ↥X ≃ Fin X.card := Fintype.equivFinOfCardEq (Fintype.card_coe X)
  let rep (x : ↥X) : H →* A :=
    if h : ∃ φ : H →* A, encode φ = x.val then h.choose else 1
  let F (i : Fin k) : H →* A :=
    if h : i.val < X.card then rep (e.symm ⟨i.val, h⟩) else 1
  refine ⟨F, fun φ => ?_⟩
  obtain ⟨a, u, ha⟩ := hcover φ
  let ψ := (MulAut.conj a).toMonoidHom.comp (φ.comp u.toMonoidHom)
  let x : ↥X := ⟨encode ψ, ha⟩
  have hψ : F (Fin.castLE hX (e x)) = ψ := by
    dsimp only [F, Fin.val_castLE]
    rw [dite_eq_left (e x).isLt, e.symm_apply_apply]
    have hex : ∃ f : H →* A, encode f = x.val := ⟨ψ, rfl⟩
    dsimp only [rep]
    rw [dite_eq_left hex]
    exact hencode hex.choose_spec
  refine ⟨Fin.castLE hX (e x), a⁻¹, u.symm, MonoidHom.ext fun y => ?_⟩
  rw [hψ]
  simp [ψ, MulAut.conj_apply, mul_assoc]

private abbrev C := Multiplicative (ZMod 4)
private abbrev K := Multiplicative (ZMod 2 × ZMod 2)

private theorem cyclic_four_generator_pow : cyclicFourGenerator ^ 4 = 1 := by
  decide +kernel

private theorem cyclic_four_image_injective {A : Type*} [Group A] :
    Function.Injective (fun f : C →* A => f cyclicFourGenerator) := by
  intro f g h
  apply MonoidHom.ext
  intro x
  obtain ⟨i, rfl⟩ := cyclicFourGenerator_cover x
  change f cyclicFourGenerator = g cyclicFourGenerator at h
  rw [map_pow, map_pow, h]

private def cyclicFourInversion : MulAut C where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' x y := by simp [mul_comm]

/-- A covering of cyclic generator images gives a covering of cyclic actions. -/
theorem cyclic_four_action_chart_of_generators {A : Type*} [Group A] {k : ℕ}
    (h : ∃ X : Finset A, X.card ≤ k ∧ ∀ a : A, a ^ 4 = 1 →
      ∃ b ∈ X, ∃ u : A, u * a * u⁻¹ = b ∨ u * a⁻¹ * u⁻¹ = b) :
    HasConjugateActionChart (Multiplicative (ZMod 4)) A k := by
  obtain ⟨X, hX, hrep⟩ := h
  refine conjugate_action_chart_of_codes _ cyclic_four_image_injective X hX (fun φ => ?_)
  have hpow : (φ cyclicFourGenerator) ^ 4 = 1 := by
    rw [← map_pow, cyclic_four_generator_pow, map_one]
  obtain ⟨b, hb, u, hu | hu⟩ := hrep (φ cyclicFourGenerator) hpow
  · refine ⟨u, 1, ?_⟩
    change u * φ cyclicFourGenerator * u⁻¹ ∈ X
    rwa [hu]
  · refine ⟨u, cyclicFourInversion, ?_⟩
    change u * φ cyclicFourGenerator⁻¹ * u⁻¹ ∈ X
    rwa [map_inv, hu]

private theorem map_klein_basis {A : Type*} [Group A] (φ : K →* A) (i : Fin 3) :
    φ (kleinFourNonidentity i) =
      ![φ kleinFourFirst, φ kleinFourSecond, φ kleinFourFirst * φ kleinFourSecond] i := by
  have hproduct : kleinFourNonidentity 2 = kleinFourFirst * kleinFourSecond := by decide +kernel
  fin_cases i
  · rfl
  · rfl
  · change φ (kleinFourNonidentity 2) = _
    rw [hproduct, map_mul]
    rfl

private theorem klein_four_images_injective {A : Type*} [Group A] :
    Function.Injective (fun f : K →* A => (f kleinFourFirst, f kleinFourSecond)) := by
  intro f g h
  have hfirst : f kleinFourFirst = g kleinFourFirst := congrArg Prod.fst h
  have hsecond : f kleinFourSecond = g kleinFourSecond := congrArg Prod.snd h
  apply MonoidHom.ext
  intro x
  rcases klein_four_cover x with rfl | rfl | rfl | rfl
  · rw [map_one, map_one]
  · exact hfirst
  · exact hsecond
  · rw [map_mul, map_mul, hfirst, hsecond]

/-- A covering of Klein four generator pairs gives a covering of Klein four actions. -/
theorem klein_four_action_chart_of_generators {A : Type*} [Group A] {k : ℕ}
    (h : ∃ Y : Finset (A × A), Y.card ≤ k ∧ ∀ a b : A, a ^ 2 = 1 → b ^ 2 = 1 → Commute a b →
      ∃ ab ∈ Y, ∃ (u : A) (i j : Fin 3), i ≠ j ∧
        (u * ![a, b, a * b] i * u⁻¹, u * ![a, b, a * b] j * u⁻¹) = ab) :
    HasConjugateActionChart (Multiplicative (ZMod 2 × ZMod 2)) A k := by
  obtain ⟨Y, hY, hrep⟩ := h
  refine conjugate_action_chart_of_codes _ klein_four_images_injective Y hY (fun φ => ?_)
  have hfirst : (φ kleinFourFirst) ^ 2 = 1 := by rw [← map_pow, klein_four_first_sq, map_one]
  have hsecond : (φ kleinFourSecond) ^ 2 = 1 := by rw [← map_pow, klein_four_second_sq, map_one]
  have hcomm : Commute (φ kleinFourFirst) (φ kleinFourSecond) :=
    (Commute.all kleinFourFirst kleinFourSecond).map φ
  obtain ⟨ab, hab, u, i, j, hij, hu⟩ := hrep _ _ hfirst hsecond hcomm
  refine ⟨u, kleinFourBasisChange i j hij, ?_⟩
  have hfirst' : kleinFourBasisChange i j hij kleinFourFirst = kleinFourNonidentity i :=
    kleinFourBasisChange_apply_x i j hij
  have hsecond' : kleinFourBasisChange i j hij kleinFourSecond = kleinFourNonidentity j :=
    kleinFourBasisChange_apply_y i j hij
  change (u * φ (kleinFourBasisChange i j hij kleinFourFirst) * u⁻¹,
    u * φ (kleinFourBasisChange i j hij kleinFourSecond) * u⁻¹) ∈ Y
  rwa [hfirst', hsecond', map_klein_basis, map_klein_basis, hu]

end Erdos1160
