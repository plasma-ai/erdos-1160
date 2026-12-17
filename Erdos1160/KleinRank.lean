module

public import Erdos1160.InvolutionCharacterCongruence
public import Erdos1160.KleinColumn

/-! # Character sums and fixed spaces -/

@[expose] public section

open Finset Module

namespace Erdos1160.Klein

variable {G : Type} [Group G] [Fintype G] (χ : Irr G)

noncomputable def moduleRep :=
  Representation.ofModule' (k := ℂ) (G := G) χ.exists_simple'.choose

theorem moduleRep_char (x : G) : (moduleRep χ).character x = χ x := by
  change (moduleRep χ).character x = χ.toClassFunction x
  have h := congrArg (fun φ : ClassFunction G => φ x) χ.exists_simple'.choose_spec.2
  rw [show χ.toClassFunction x = _ from h,
    MonoidAlgebra.moduleCharacter_eq_ofModule'_character]
  rfl

variable {H L : Type} [Group H] [Group L]

noncomputable def fixedRank (f : H →* G) : ℕ :=
  let σ : Representation ℂ H χ.exists_simple'.choose := (moduleRep χ).comp f
  finrank ℂ σ.invariants

theorem fixedRank_sum [Fintype H] (f : H →* G) :
    (Nat.card H : ℂ)⁻¹ * ∑ x : H, χ (f x) = (fixedRank χ f : ℂ) := by
  let : Invertible (Nat.card H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let σ : Representation ℂ H χ.exists_simple'.choose := (moduleRep χ).comp f
  have he (x : H) : χ (f x) = σ.character x := (moduleRep_char χ (f x)).symm
  simp_rw [he]
  exact σ.card_inv_mul_sum_char_eq_finrank

theorem fixedRank_le (f : H →* G) : fixedRank χ f ≤ χ.degreeNat := by
  have he : finrank ℂ χ.exists_simple'.choose = χ.degreeNat := by
    have h := moduleRep_char χ 1
    rw [Representation.char_one, Irr.degreeNat_spec] at h
    exact_mod_cast h
  rw [← he]
  exact Submodule.finrank_le _

theorem fixedRank_mono (f : H →* G) (g : L →* G) (h : ∀ y : L, ∃ x : H, f x = g y) :
    fixedRank χ f ≤ fixedRank χ g := by
  apply Submodule.finrank_mono
  intro v hv y
  obtain ⟨x, hx⟩ := h y
  change moduleRep χ (g y) v = v
  rw [← hx]
  exact hv x

theorem fixedRank_eq [IsSimpleGroup G] (hns : ¬ Group.IsSolvable G) (hne : χ ≠ Irr.one)
    (F : Subgroup G) (h : fixedRank χ F.subtype = χ.degreeNat) : F = ⊥ := by
  let σ : Representation ℂ F χ.exists_simple'.choose := (moduleRep χ).comp F.subtype
  have htop : σ.invariants = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change fixedRank χ F.subtype = _
    rw [h]
    have he := moduleRep_char χ 1
    rw [Representation.char_one, Irr.degreeNat_spec] at he
    exact_mod_cast he.symm
  apply eq_bot_iff.mpr
  intro x hx
  let z : F := ⟨x, hx⟩
  have he : moduleRep χ x = moduleRep χ 1 := by
    rw [map_one]
    apply LinearMap.ext
    intro v
    have hv : v ∈ σ.invariants := htop ▸ Submodule.mem_top
    exact hv z
  rw [Subgroup.mem_bot]
  by_contra hne'
  apply nonprincipal_norm_ne_degree hns hne hne'
  have hχ : χ x = χ 1 := by
    rw [← moduleRep_char, ← moduleRep_char, Representation.character, he]
    rfl
  rw [hχ, Irr.degreeNat_spec]
  simp

end Erdos1160.Klein
