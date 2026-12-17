module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Set.Card
public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Data.Finite.Perm

@[expose] public section

open Equiv MulAction Subgroup

namespace Erdos1160

/-- Permutation representations with no point fixed by the whole group. -/
abbrev NoFixedAction (P X : Type) [Group P] :=
  {a : P →* Perm X // ∀ x, ∃ g, a g x ≠ x}

instance {P X : Type} [Group P] [Finite P] [Finite X] : Finite (NoFixedAction P X) :=
  Finite.of_injective (fun a : NoFixedAction P X => (a.val : P → Perm X))
    (fun _ _ he => Subtype.ext (DFunLike.coe_injective he))

abbrev PointedCosetEmbedding {P X : Type} [Group P] (H : Subgroup P) (x : X) :=
  {f : (P ⧸ H) ↪ X // f (QuotientGroup.mk 1) = x}

private noncomputable def orbitSumEquiv {P X : Type} [Group P] {H : Subgroup P}
    (f : (P ⧸ H) ↪ X) : ((P ⧸ H) ⊕ ((Set.range f)ᶜ : Set X)) ≃ X := by
  classical
  exact ((Equiv.ofInjective f f.injective).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl (Set.range f))

private abbrev OrbitCode {P X : Type} [Group P] (x : X) :=
  Σ H : {H : Subgroup P // 1 < H.index ∧ H.index ≤ Nat.card X},
    Σ f : PointedCosetEmbedding H.val x, NoFixedAction P ((Set.range f.val)ᶜ : Set X)

private noncomputable def readOrbitCode {P X : Type} [Group P] {x : X}
    (c : OrbitCode (P := P) x) : P →* Perm X :=
  (orbitSumEquiv c.2.1.val).permCongrHom.toMonoidHom.comp
    ((Perm.sumCongrHom _ _).comp ((toPermHom P (P ⧸ c.1.val)).prod c.2.2.val))

/-- Recording the orbit of one point leaves an action without fixed points on its complement. -/
theorem card_noFixedAction_le_orbit_codes {P X : Type} [Group P] [Finite P] [Finite X] (x : X) :
    Nat.card (NoFixedAction P X) ≤
      Nat.card (Σ H : {H : Subgroup P // 1 < H.index ∧ H.index ≤ Nat.card X},
        Σ f : PointedCosetEmbedding H.val x, NoFixedAction P ((Set.range f.val)ᶜ : Set X)) := by
  classical
  let D := OrbitCode (P := P) x
  have hcover (a : NoFixedAction P X) : ∃ c : D, readOrbitCode c = a.val := by
    let : MulAction P X := MulAction.compHom X a.val
    let H := stabilizer P x
    let f : (P ⧸ H) ↪ X := ⟨ofQuotientStabilizer P x, injective_ofQuotientStabilizer P x⟩
    have h₁ : 1 < H.index := by
      apply one_lt_index_of_ne_top
      intro he
      obtain ⟨g, hg⟩ := a.property x
      exact hg (show g ∈ H from he ▸ mem_top g)
    have h₂ : H.index ≤ Nat.card X := (index_eq_card H) ▸ Nat.card_le_card_of_injective f f.injective
    have hf : f (QuotientGroup.mk 1) = x := one_smul P x
    let Y := (Set.range f)ᶜ
    have hmove (g : P) (y : X) (hy : y ∈ Y) : a.val g y ∈ Y := by
      rintro ⟨q, hq⟩
      apply hy
      refine ⟨g⁻¹ • q, ?_⟩
      change ofQuotientStabilizer P x (g⁻¹ • q) = y
      rw [ofQuotientStabilizer_smul]
      change (g⁻¹ : P) • f q = y
      rw [hq]
      exact inv_smul_smul g y
    let b : P →* Perm Y :=
      { toFun g := (a.val g).subtypePermOfFintype (hmove g)
        map_one' := by ext y; exact Equiv.congr_fun a.val.map_one _
        map_mul' g h := by ext y; exact Equiv.congr_fun (a.val.map_mul g h) _ }
    have bfree (y : Y) : ∃ g, b g y ≠ y := by
      obtain ⟨g, hg⟩ := a.property y.val
      exact ⟨g, fun h => hg (congrArg Subtype.val h)⟩
    let c : D := ⟨⟨H,h₁,h₂⟩, ⟨f,hf⟩, b, bfree⟩
    refine ⟨c, ?_⟩
    apply MonoidHom.ext
    intro g
    apply Equiv.ext
    intro y
    obtain ⟨z,rfl⟩ := (orbitSumEquiv f).surjective y
    change orbitSumEquiv f ((Equiv.sumCongr (toPermHom P (P ⧸ H) g) (b g)) ((orbitSumEquiv f).symm ((orbitSumEquiv f) z))) = _
    rw [(orbitSumEquiv f).symm_apply_apply]
    cases z with
    | inl q => exact ofQuotientStabilizer_smul P x g q
    | inr y => rfl
  let pick (a : NoFixedAction P X) : D := (hcover a).choose
  have hi : Function.Injective pick := fun a b e => Subtype.ext
    ((hcover a).choose_spec.symm.trans ((congrArg readOrbitCode e).trans (hcover b).choose_spec))
  let : Finite (Subgroup P) := Finite.of_injective (fun H : Subgroup P => (H : Set P)) SetLike.coe_injective
  exact Nat.card_le_card_of_injective pick hi

end Erdos1160
