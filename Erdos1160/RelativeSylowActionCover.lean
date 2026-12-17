module

public import Erdos1160.NormalAbelianHallCount
public import Mathlib.GroupTheory.Sylow

import Mathlib.Tactic.Group

@[expose] public section

open MulAction

namespace Erdos1160

/-- Sylow conjugacy can be realized inside the kernel of a surjection onto a p-group. -/
theorem exists_sylow_conjugator_in_ker_of_pgroup_quotient
    {X P : Type*} [Group X] [Finite X] [Group P] {p : ℕ} [Fact p.Prime]
    (f : X →* P) (hf : Function.Surjective f) (hP : IsPGroup p P)
    (S T : Sylow p X) : ∃ x : X, f x = 1 ∧ x • S = T := by
  have htop : T.toSubgroup.map f = ⊤ := by
    have htopP : IsPGroup p (⊤ : Subgroup P) := hP.of_injective _ (⊤ : Subgroup P).subtype_injective
    exact ((T.mapSurjective hf).is_maximal' htopP le_top).symm
  obtain ⟨x, hx⟩ := exists_smul_eq X S T
  have hm : f x ∈ T.toSubgroup.map f := htop ▸ Subgroup.mem_top _
  obtain ⟨t, ht, htx⟩ := hm
  refine ⟨t⁻¹ * x, ?_, ?_⟩
  · rw [map_mul, map_inv, htx, inv_mul_cancel]
  · rw [mul_smul, hx, Sylow.smul_eq_iff_mem_normalizer]
    exact T.toSubgroup.le_normalizer (T.toSubgroup.inv_mem ht)

/-- Pairs of source elements and target elements whose conjugations agree
on the specified homomorphism. -/
private def actionPairSubgroup {R P A : Type*} [Group R] [Group P] [Group A]
    (θ : P →* MulAut R) (f : R →* A) : Subgroup (P × A) where
  carrier := {x | ∀ r : R, x.2 * f r * x.2⁻¹ = f (θ x.1 r)}
  one_mem' := by
    intro r
    change (1 : A) * f r * 1⁻¹ = f (θ 1 r)
    simp
  mul_mem' := by
    intro x y hx hy r
    change ∀ t : R, x.2 * f t * x.2⁻¹ = f (θ x.1 t) at hx
    change ∀ t : R, y.2 * f t * y.2⁻¹ = f (θ y.1 t) at hy
    change (x.2 * y.2) * f r * (x.2 * y.2)⁻¹ = f (θ (x.1 * y.1) r)
    rw [map_mul, MulAut.mul_apply, ← hx, ← hy]
    group
  inv_mem' := by
    intro x hx r
    change ∀ t : R, x.2 * f t * x.2⁻¹ = f (θ x.1 t) at hx
    change x.2⁻¹ * f r * x.2⁻¹⁻¹ = f (θ x.1⁻¹ r)
    have hr : θ x.1 (θ x.1⁻¹ r) = r := by
      rw [map_inv, MulAut.inv_apply, MulEquiv.apply_symm_apply]
    calc
      _ = x.2⁻¹ * f (θ x.1 (θ x.1⁻¹ r)) * x.2⁻¹⁻¹ := by rw [hr]
      _ = _ := by rw [← hx (θ x.1⁻¹ r)]; group

/-- Once a restricted action on a normal subgroup is fixed, its compatible
p-subgroup actions can all use the same target Sylow subgroup after conjugating
by elements that preserve the restricted action. -/
theorem exists_relative_sylow_action_normalization
    {Q A : Type*} [Group Q] [Group A] [Finite Q] [Finite A]
    (R P : Subgroup Q) [R.Normal] {p : ℕ} [Fact p.Prime] (hP : IsPGroup p P)
    (f : R →* A) :
    ∃ T : Sylow p A, ∀ φ : Q →* A, φ.comp R.subtype = f →
      ∃ c : A, (∀ r : R, c * f r * c⁻¹ = f r) ∧
        ∀ x : P, c * φ x * c⁻¹ ∈ T.toSubgroup := by
  classical
  let θ : P →* MulAut R := (MulAut.conjNormal (H := R)).comp P.subtype
  let K := actionPairSubgroup θ f
  let π : K →* P := (MonoidHom.fst P A).comp K.subtype
  let ρ : K →* A := (MonoidHom.snd P A).comp K.subtype
  let U : Sylow p K := default
  obtain ⟨T, hT⟩ := (U.isPGroup'.map ρ).exists_le_sylow
  refine ⟨T, fun φ hφ => ?_⟩
  have hf (r : R) : φ r = f r := DFunLike.congr_fun hφ r
  let lift : P →* K :=
    ((MonoidHom.id P).prod (φ.comp P.subtype)).codRestrict K (fun x r => by
      change φ x * f r * (φ x)⁻¹ = f (θ x r)
      rw [← hf r, ← hf (θ x r), ← map_inv, ← map_mul, ← map_mul]
      rfl)
  have hπ : Function.Surjective π := fun x => ⟨lift x, rfl⟩
  obtain ⟨V, hV⟩ := (hP.of_surjective lift.rangeRestrict lift.rangeRestrict_surjective).exists_le_sylow
  obtain ⟨c, hcπ, hc⟩ := exists_sylow_conjugator_in_ker_of_pgroup_quotient π hπ hP V U
  refine ⟨ρ c, ?_, ?_⟩
  · intro r
    change c.val.2 * f r * c.val.2⁻¹ = f r
    have he := c.property r
    change c.val.2 * f r * c.val.2⁻¹ = f (θ c.val.1 r) at he
    change c.val.1 = 1 at hcπ
    rwa [hcπ, map_one, MulAut.one_apply] at he
  · intro x
    have hx : lift x ∈ V.toSubgroup := hV (show lift x ∈ lift.range from ⟨x, rfl⟩)
    have hmem : c * lift x * c⁻¹ ∈ U.toSubgroup := by
      rw [← hc, Sylow.coe_subgroup_smul]
      exact Subgroup.mem_map_of_mem _ hx
    have hm := hT (Subgroup.mem_map_of_mem ρ hmem)
    change ρ c * ρ (lift x) * (ρ c)⁻¹ ∈ T.toSubgroup
    simpa only [map_mul, map_inv] using hm

/-- A prime-power complement and a normal 2-subgroup can be counted by
homomorphisms into the corresponding target Sylow subgroups. -/
theorem exists_two_normal_relative_action_cover
    {Q A : Type*} [Group Q] [Finite Q] [Group A] [Finite A]
    {p B : ℕ} [Fact p.Prime] (R P : Subgroup Q) [R.Normal]
    (hR : IsPGroup 2 R) (hP : IsPGroup p P) (hgen : R ⊔ P = ⊤)
    (S : Sylow 2 A) (hB : ∀ T : Sylow p A, Nat.card T ≤ B) :
    ∃ A₀ : Set (Q →* A),
      Nat.card A₀ ≤ Nat.card S ^ Group.rank R * B ^ Group.rank P ∧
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
      _ ≤ _ := Nat.mul_le_mul_right _ card_monoidHom_le_pow_rank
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

/-- info: 'Erdos1160.exists_two_normal_relative_action_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_two_normal_relative_action_cover
