module

import all Erdos1160.NilpotentActionRepresentatives
import Erdos1160.RelativeSylowActionCover

/-!
# Extending conjugacy representatives across a cyclic subgroup
-/

@[expose] public section

namespace Erdos1160

/-- A cyclic prime-power subgroup adds one Sylow-sized factor to the action count
when it generates the domain together with the normal subgroup. -/
private theorem HasConjugateHomRepresentatives.extend_cyclic
    {Q A : Type} [Group Q] [Finite Q] [Group A] [Finite A]
    {p B C : ℕ} [Fact p.Prime] (R P : Subgroup Q) [R.Normal] [IsCyclic P]
    (hP : IsPGroup p P) (hgen : R ⊔ P = ⊤)
    (hR : HasConjugateHomRepresentatives R A C) (hB : ∀ T : Sylow p A, Nat.card T ≤ B) :
    HasConjugateHomRepresentatives Q A (C * B) := by
  classical
  obtain ⟨I, hI, f, hcard, hf⟩ := hR
  let : Fintype I := Fintype.ofFinite I
  choose T hT using fun i : I => exists_relative_sylow_action_normalization R P hP (f i)
  obtain ⟨x, hx⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic P)
  have hclosure : Subgroup.closure ({x} : Set P) = ⊤ := (Subgroup.zpowers_eq_closure x).symm.trans hx
  let A₀ : Set (Q →* A) := {φ | ∃ i : I, φ.comp R.subtype = f i ∧ ∀ y : P, φ y ∈ T i}
  let code (φ : A₀) : Σ i : I, T i :=
    ⟨φ.property.choose, ⟨φ.val x, φ.property.choose_spec.2 x⟩⟩
  have hinj : Function.Injective code := by
    intro φ ψ he
    apply Subtype.ext
    have hleft := congrArg (fun u : Σ i : I, T i => f u.1) he
    have hvalue : φ.val x = ψ.val x :=
      congrArg (fun u : Σ i : I, T i => (u.2 : A)) he
    have hl : φ.val.comp R.subtype = ψ.val.comp R.subtype :=
      φ.property.choose_spec.1.trans (hleft.trans ψ.property.choose_spec.1.symm)
    have hr : φ.val.comp P.subtype = ψ.val.comp P.subtype := by
      apply MonoidHom.eq_of_eqOn_dense hclosure
      intro y hy
      rwa [Set.mem_singleton_iff.mp hy]
    have hle : R ⊔ P ≤ φ.val.eqLocus ψ.val :=
      sup_le (fun y hy => DFunLike.congr_fun hl (⟨y, hy⟩ : R))
        (fun y hy => DFunLike.congr_fun hr (⟨y, hy⟩ : P))
    ext y
    exact hle (hgen ▸ Subgroup.mem_top y)
  let : Finite A₀ := Finite.of_injective (fun φ : A₀ => (φ.val : Q → A))
    (fun _ _ h => Subtype.ext (DFunLike.coe_injective h))
  refine ⟨A₀, inferInstance, Subtype.val, ?_, ?_⟩
  · calc
      _ ≤ Nat.card (Σ i : I, T i) := Nat.card_le_card_of_injective code hinj
      _ = ∑ i : I, Nat.card (T i) := Nat.card_sigma
      _ ≤ ∑ _ : I, B := Finset.sum_le_sum fun i _ => hB (T i)
      _ = Nat.card I * B := by simp [Nat.card_eq_fintype_card]
      _ ≤ C * B := Nat.mul_le_mul_right _ hcard
  · intro φ
    obtain ⟨i, e, he⟩ := hf (φ.comp R.subtype)
    let φ₀ := (MulAut.conj e).toMonoidHom.comp φ
    have he₀ : φ₀.comp R.subtype = f i := he
    obtain ⟨c, hc, hmem⟩ := hT i φ₀ he₀
    let ψ := (MulAut.conj (c * e)).toMonoidHom.comp φ
    have hcomp : ψ = (MulAut.conj c).toMonoidHom.comp φ₀ := by
      ext y
      simp [φ₀, ψ, MulAut.conj_apply, mul_assoc]
    have hψ : ψ ∈ A₀ := by
      refine ⟨i, ?_, ?_⟩
      · rw [hcomp]
        ext y
        change c * φ₀ y * c⁻¹ = f i y
        have hy : φ₀ y = f i y := DFunLike.congr_fun he₀ y
        exact hy ▸ hc y
      · intro y
        rw [hcomp]
        exact hmem y
    exact ⟨⟨ψ, hψ⟩, c * e, rfl⟩

end Erdos1160
