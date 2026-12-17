module

public import Erdos1160.RelativeSylowActionCover

/-!
# Counting the restricted Sylow two actions
-/

@[expose] public section

namespace Erdos1160

/-- A bound on the number of restricted Sylow two actions can be used
directly in the action cover for a normal two-subgroup. -/
theorem exists_two_normal_relative_action_cover_of_hom_count
    {Q A : Type*} [Group Q] [Finite Q] [Group A] [Finite A]
    {p B : ℕ} [Fact p.Prime] (R P : Subgroup Q) [R.Normal]
    (hR : IsPGroup 2 R) (hP : IsPGroup p P) (hgen : R ⊔ P = ⊤)
    (S : Sylow 2 A) (hB : ∀ T : Sylow p A, Nat.card T ≤ B) :
    ∃ A₀ : Set (Q →* A),
      Nat.card A₀ ≤ Nat.card (R →* S) * B ^ Group.rank P ∧
      ∀ φ : Q →* A, ∃ e : A, (MulAut.conj e).toMonoidHom.comp φ ∈ A₀ := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f (ψ : R →* S) := S.toSubgroup.subtype.comp ψ
  choose T hT using fun ψ : R →* S =>
    exists_relative_sylow_action_normalization R P hP (f ψ)
  let A₀ : Set (Q →* A) := {φ | ∃ ψ : R →* S,
    φ.comp R.subtype = f ψ ∧ ∀ x : P, φ x ∈ (T ψ).toSubgroup}
  let code (φ : A₀) : Σ ψ : R →* S, (P →* T ψ) :=
    ⟨φ.2.choose, (φ.1.comp P.subtype).codRestrict (T φ.2.choose).toSubgroup
      φ.2.choose_spec.2⟩
  have hinj : Function.Injective code := by
    intro φ ψ he
    apply Subtype.ext
    have hleft := congrArg (fun u : Σ x : R →* S, (P →* T x) => f u.1) he
    have hright := congrArg
      (fun u : Σ x : R →* S, (P →* T x) => (T u.1).toSubgroup.subtype.comp u.2) he
    have hl : φ.1.comp R.subtype = ψ.1.comp R.subtype :=
      φ.2.choose_spec.1.trans (hleft.trans ψ.2.choose_spec.1.symm)
    have hr : φ.1.comp P.subtype = ψ.1.comp P.subtype := hright
    have hle : R ⊔ P ≤ φ.1.eqLocus ψ.1 :=
      sup_le (fun x hx => DFunLike.congr_fun hl (⟨x, hx⟩ : R))
        (fun x hx => DFunLike.congr_fun hr (⟨x, hx⟩ : P))
    ext x
    exact hle (hgen ▸ Subgroup.mem_top x)
  let : Finite (R →* S) :=
    Finite.of_injective (fun e : R →* S => (e : R → S)) DFunLike.coe_injective
  let : Fintype (R →* S) := Fintype.ofFinite _
  let (ψ : R →* S) : Finite (P →* T ψ) :=
    Finite.of_injective (fun e : P →* T ψ => (e : P → T ψ)) DFunLike.coe_injective
  refine ⟨A₀, ?_, ?_⟩
  · calc
      _ ≤ Nat.card (Σ ψ : R →* S, (P →* T ψ)) := Nat.card_le_card_of_injective code hinj
      _ = ∑ ψ : R →* S, Nat.card (P →* T ψ) := Nat.card_sigma
      _ ≤ ∑ _ψ : R →* S, B ^ Group.rank P := Finset.sum_le_sum fun ψ _ =>
        (card_monoidHom_le_pow_rank (P := P) (Q := T ψ)).trans (Nat.pow_le_pow_left (hB _) _)
      _ = Nat.card (R →* S) * B ^ Group.rank P := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_eq_nat_card]
        rfl
  · intro φ
    obtain ⟨ψ, e, he⟩ := exists_conj_hom_into_sylow hR S (φ.comp R.subtype)
    let φ₀ := (MulAut.conj e).toMonoidHom.comp φ
    have he₀ : φ₀.comp R.subtype = f ψ := he.symm
    obtain ⟨c, hc, hmem⟩ := hT ψ φ₀ he₀
    have hcomp : (MulAut.conj (c * e)).toMonoidHom.comp φ =
        (MulAut.conj c).toMonoidHom.comp φ₀ := by
      ext x
      simp [φ₀, MulAut.conj_apply, mul_assoc]
    refine ⟨c * e, ψ, ?_, ?_⟩
    · rw [hcomp]
      ext x
      change c * φ₀ x * c⁻¹ = f ψ x
      have hx : φ₀ x = f ψ x := DFunLike.congr_fun he₀ x
      exact hx ▸ hc x
    · intro x
      rw [hcomp]
      exact hmem x

end Erdos1160

/-- info: 'Erdos1160.exists_two_normal_relative_action_cover_of_hom_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_two_normal_relative_action_cover_of_hom_count
