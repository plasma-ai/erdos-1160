module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.GroupTheory.Sylow

/-!
# Conjugacy of prime-order actions

If the square of a prime does not divide the order of the automorphism group, the images
of all nontrivial actions of a group of that prime order are Sylow subgroups. More generally,
conjugating and reparametrizing the action leaves one representative per subgroup of order
`p` in a chosen Sylow subgroup, together with the trivial action.
-/

@[expose] public section

open scoped Pointwise
open MulAction SemidirectProduct

namespace Erdos1160

variable {P C : Type*} [Group P] [Finite P] [Group C]

local instance : Finite (MulAut P) :=
  Finite.of_injective (fun e : MulAut P => (e : P → P)) DFunLike.coe_injective

omit [Finite P] in
private theorem injective_of_prime_card_of_ne_one {p : ℕ} [Fact p.Prime]
    (hC : Nat.card C = p) (φ : C →* MulAut P) (hne : φ ≠ 1) : Function.Injective φ := by
  let : Fact (Nat.card C).Prime := ⟨hC ▸ Fact.out (p := p.Prime)⟩
  exact (MonoidHom.ker_eq_bot_iff _).mp
    (φ.ker.eq_bot_or_eq_top_of_prime_card.resolve_right (hne ∘ MonoidHom.ker_eq_top_iff.mp))

omit [Finite P] in
/-- The action is trivial when the prime order of the acting group does not divide the
order of the automorphism group. -/
theorem prime_action_eq_one_of_not_dvd {p : ℕ} [Fact p.Prime] (hC : Nat.card C = p)
    (hAut : ¬ p ∣ Nat.card (MulAut P)) (φ : C →* MulAut P) : φ = 1 := by
  by_contra hne
  have hφ := injective_of_prime_card_of_ne_one hC φ hne
  have hcard := (Nat.card_congr (MonoidHom.ofInjective hφ).symm.toEquiv).trans hC
  exact hAut (hcard ▸ φ.range.card_subgroup_dvd_card)

private theorem exists_sylow_range_eq {p : ℕ} [Fact p.Prime] (hC : Nat.card C = p)
    (hAut : ¬ p ^ 2 ∣ Nat.card (MulAut P)) (φ : C →* MulAut P) (hφ : Function.Injective φ) :
    ∃ S : Sylow p (MulAut P), (S : Subgroup (MulAut P)) = φ.range := by
  have hcard : Nat.card φ.range = p :=
    (Nat.card_congr (MonoidHom.ofInjective hφ).symm.toEquiv).trans hC
  have hp : IsPGroup p φ.range := IsPGroup.of_card (n := 1) (by simpa using hcard)
  obtain ⟨S, hS⟩ := hp.exists_le_sylow
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp S.isPGroup'
  have hle : n ≤ 1 := by
    by_contra! h
    have hdvd := S.toSubgroup.card_subgroup_dvd_card
    rw [show Nat.card (S : Subgroup (MulAut P)) = p ^ n from hn] at hdvd
    exact hAut ((pow_dvd_pow p (by omega : 2 ≤ n)).trans hdvd)
  refine ⟨S, (Subgroup.eq_of_le_of_card_ge hS ?_).symm⟩
  rw [hcard, show Nat.card (S : Subgroup (MulAut P)) = p ^ n from hn]
  simpa only [pow_one] using Nat.pow_le_pow_right (Fact.out (p := p.Prime)).pos hle

omit [Finite P] in
private theorem semidirect_mulEquiv_of_conj_range_eq (φ ψ : C →* MulAut P) (a : MulAut P)
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (hrange : ((MulAut.conj a).toMonoidHom.comp φ).range = ψ.range) :
    Nonempty (P ⋊[φ] C ≃* P ⋊[ψ] C) := by
  let χ := (MulAut.conj a).toMonoidHom.comp φ
  have hχ : Function.Injective χ := (MulAut.conj a).injective.comp hφ
  let e := (MonoidHom.ofInjective hχ).trans
    ((MulEquiv.subgroupCongr hrange).trans (MonoidHom.ofInjective hψ).symm)
  have he (x : C) : ψ (e x) = MulAut.conj a (φ x) := by
    simp only [e, MulEquiv.trans_apply, MonoidHom.apply_ofInjective_symm]
    rfl
  refine ⟨SemidirectProduct.congr a e (fun x => ?_)⟩
  ext y
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply, he x, MulAut.conj_apply,
    MulAut.mul_apply, MulAut.mul_apply]
  change a (φ x y) = a (φ x (a.symm (a y)))
  rw [MulEquiv.symm_apply_apply]

/-- All nontrivial actions give isomorphic semidirect products if the prime occurs at
most once in the automorphism group order. -/
theorem semidirect_mulEquiv_of_prime_sq_not_dvd {p : ℕ} [Fact p.Prime] (hC : Nat.card C = p)
    (hAut : ¬ p ^ 2 ∣ Nat.card (MulAut P)) (φ ψ : C →* MulAut P) (hφ : φ ≠ 1) (hψ : ψ ≠ 1) :
    Nonempty (P ⋊[φ] C ≃* P ⋊[ψ] C) := by
  have hφi := injective_of_prime_card_of_ne_one hC φ hφ
  have hψi := injective_of_prime_card_of_ne_one hC ψ hψ
  obtain ⟨S, hS⟩ := exists_sylow_range_eq hC hAut φ hφi
  obtain ⟨T, hT⟩ := exists_sylow_range_eq hC hAut ψ hψi
  obtain ⟨a, ha⟩ := exists_smul_eq (MulAut P) S T
  have hMap := congrArg (fun U : Sylow p (MulAut P) => (U : Subgroup (MulAut P))) ha
  rw [Sylow.coe_subgroup_smul, hS, hT] at hMap
  apply semidirect_mulEquiv_of_conj_range_eq φ ψ a hφi hψi
  rw [MonoidHom.range_comp]
  exact hMap

/-- Nontrivial prime-order actions are represented by the subgroups of order
`p` in a chosen Sylow subgroup of the automorphism group. -/
theorem exists_nontrivial_prime_action_representatives_in_sylow {p : ℕ} [Fact p.Prime]
    (hC : Nat.card C = p) (S : Sylow p (MulAut P)) :
    ∃ ψ : {H : Subgroup S.toSubgroup // Nat.card H = p} → (C →* MulAut P),
      ∀ φ : C →* MulAut P, φ ≠ 1 → ∃ i,
        Nonempty (P ⋊[φ] C ≃* P ⋊[ψ i] C) := by
  classical
  let K := {H : Subgroup S.toSubgroup // Nat.card H = p}
  let u (H : K) : C ≃* H.val := mulEquivOfPrimeCardEq hC H.property
  let ψ (H : K) : C →* MulAut P :=
    S.toSubgroup.subtype.comp (H.val.subtype.comp (u H).toMonoidHom)
  refine ⟨ψ, fun φ hφ => ?_⟩
  have hφi := injective_of_prime_card_of_ne_one hC φ hφ
  have hφcard : Nat.card φ.range = p :=
    (Nat.card_congr (MonoidHom.ofInjective hφi).symm.toEquiv).trans hC
  have hφp : IsPGroup p φ.range := IsPGroup.of_card (n := 1) (by simpa using hφcard)
  obtain ⟨T, hT⟩ := hφp.exists_le_sylow
  obtain ⟨a, ha⟩ := exists_smul_eq (MulAut P) T S
  have haMap := congrArg (fun U : Sylow p (MulAut P) => U.toSubgroup) ha
  rw [Sylow.coe_subgroup_smul] at haMap
  let χ := (MulAut.conj a).toMonoidHom.comp φ
  have hχS : χ.range ≤ S.toSubgroup := by
    change ((MulAut.conj a).toMonoidHom.comp φ).range ≤ _
    rw [MonoidHom.range_comp, ← haMap]
    exact Subgroup.map_mono hT
  have hχi : Function.Injective χ := (MulAut.conj a).injective.comp hφi
  let H : K := ⟨χ.range.subgroupOf S.toSubgroup,
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hχS).toEquiv).trans
      ((Nat.card_congr (MonoidHom.ofInjective hχi).symm.toEquiv).trans hC)⟩
  refine ⟨H, semidirect_mulEquiv_of_conj_range_eq φ (ψ H) a hφi ?_ ?_⟩
  · exact Subtype.val_injective.comp (Subtype.val_injective.comp (u H).injective)
  · change χ.range = (S.toSubgroup.subtype.comp (H.val.subtype.comp (u H).toMonoidHom)).range
    have htop : (u H).toMonoidHom.range = ⊤ := MonoidHom.range_eq_top.mpr (u H).surjective
    symm
    rw [MonoidHom.range_comp, MonoidHom.range_comp, htop, Subgroup.map_top, Subgroup.range_subtype]
    exact Subgroup.map_subgroupOf_eq_of_le hχS


/-- A chosen Sylow subgroup of the automorphism group supplies prime-order action
representatives. The trivial action is indexed by `none`. Each other index is
an order-`p` subgroup of the chosen Sylow subgroup. -/
theorem exists_prime_action_representatives_in_sylow {p : ℕ} [Fact p.Prime]
    (hC : Nat.card C = p) (S : Sylow p (MulAut P)) :
    ∃ ψ : Option {H : Subgroup S.toSubgroup // Nat.card H = p} → (C →* MulAut P),
      ∀ φ : C →* MulAut P, ∃ i,
        Nonempty (P ⋊[φ] C ≃* P ⋊[ψ i] C) := by
  obtain ⟨ψ, hψ⟩ := exists_nontrivial_prime_action_representatives_in_sylow hC S
  refine ⟨fun i => i.elim 1 ψ, fun φ => ?_⟩
  by_cases hφ : φ = 1
  · subst φ
    exact ⟨none, ⟨MulEquiv.refl _⟩⟩
  · obtain ⟨i, hi⟩ := hψ φ hφ
    exact ⟨some i, hi⟩

/-- The trivial action and one further action cover all semidirect products with
an acting group of order three when nine does not divide the automorphism group order. -/
theorem exists_three_action_representatives (P : Type*) [Group P] [Finite P]
    (hAut : ¬ 9 ∣ Nat.card (MulAut P)) :
    ∃ ψ : Multiplicative (ZMod 3) →* MulAut P,
      ∀ φ : Multiplicative (ZMod 3) →* MulAut P, ∃ b : Bool,
        Nonempty (P ⋊[φ] Multiplicative (ZMod 3) ≃*
          P ⋊[if b then ψ else 1] Multiplicative (ZMod 3)) := by
  classical
  let C := Multiplicative (ZMod 3)
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hC : Nat.card C = 3 := by simp [C]
  by_cases h : ∃ ψ : C →* MulAut P, ψ ≠ 1
  · obtain ⟨ψ, hψ⟩ := h
    refine ⟨ψ, fun φ => ?_⟩
    by_cases hφ : φ = 1
    · subst φ
      exact ⟨false, ⟨MulEquiv.refl _⟩⟩
    · exact ⟨true, semidirect_mulEquiv_of_prime_sq_not_dvd hC hAut φ ψ hφ hψ⟩
  · refine ⟨1, fun φ => ?_⟩
    have hφ : φ = 1 := not_not.mp (fun hf => h ⟨φ, hf⟩)
    subst φ
    exact ⟨false, ⟨MulEquiv.refl _⟩⟩

end Erdos1160

/-- info: 'Erdos1160.exists_three_action_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_three_action_representatives

/-- info: 'Erdos1160.exists_prime_action_representatives_in_sylow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_prime_action_representatives_in_sylow

/-- info: 'Erdos1160.exists_nontrivial_prime_action_representatives_in_sylow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_nontrivial_prime_action_representatives_in_sylow
