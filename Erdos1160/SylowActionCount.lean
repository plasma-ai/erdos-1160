module

public import Erdos1160.NormalAbelianHallCount
public import Mathlib.GroupTheory.Sylow

@[expose] public section

open Finset

namespace Erdos1160

/-- A choice of one Sylow subgroup for each prime generates the group. -/
theorem iSup_sylow_family_eq_top {Q : Type*} [Group Q] [Finite Q]
    (P : ∀ q : (Nat.card Q).primeFactors, Sylow q Q) :
    (⨆ q, (P q : Subgroup Q)) = ⊤ := by
  let H := ⨆ q, (P q : Subgroup Q)
  suffices hd : Nat.card Q ∣ Nat.card H by
    exact H.eq_top_of_card_eq (Nat.dvd_antisymm H.card_subgroup_dvd_card hd)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q k hq hk
  by_cases hk0 : k = 0
  · simp [hk0]
  have hqd := (dvd_pow_self q hk0).trans hk
  let i : (Nat.card Q).primeFactors := ⟨q, Nat.mem_primeFactors.mpr
    ⟨hq, hqd, Nat.card_pos.ne'⟩⟩
  let : Fact (Nat.Prime (i : ℕ)) := ⟨hq⟩
  have hpow := (hq.pow_dvd_iff_le_factorization Nat.card_pos.ne').mp hk
  have hdiv : q ^ k ∣ Nat.card (P i) := by
    rw [(P i).card_eq_multiplicity]
    exact pow_dvd_pow q hpow
  exact hdiv.trans (Subgroup.card_dvd_of_le (le_iSup (fun q => (P q : Subgroup Q)) i))

/-- The generating images of the Sylow subgroups count homomorphisms whose
restriction to each Sylow subgroup lies in a specified target. -/
theorem card_hom_le_prod_of_sylow_restrictions {Q A : Type*} [Group Q] [Finite Q]
    [Group A] [Finite A] (P : ∀ q : (Nat.card Q).primeFactors, Sylow q Q)
    (B : (Nat.card Q).primeFactors → Subgroup A) :
    Nat.card {φ : Q →* A // ∀ q (x : P q), φ x ∈ B q} ≤
      ∏ q : (Nat.card Q).primeFactors, Nat.card (B q) ^ (Nat.card Q).factorization q := by
  classical
  let I := (Nat.card Q).primeFactors
  let X := {φ : Q →* A // ∀ q (x : P q), φ x ∈ B q}
  choose s hs hg using fun q : I => Group.rank_spec (P q)
  let f (φ : X) (q : I) (x : s q) : B q := ⟨φ.1 (x.1 : Q), φ.2 q x.1⟩
  have hf : Function.Injective f := by
    intro φ ψ he
    apply Subtype.ext
    apply MonoidHom.eq_of_eqOn_dense (show Subgroup.closure (Set.univ : Set Q) = ⊤ from
      Subgroup.closure_univ)
    intro x _
    have hl : (⨆ q, (P q : Subgroup Q)) ≤ φ.1.eqLocus ψ.1 := by
      refine iSup_le fun q y hy => ?_
      let u : P q := ⟨y, hy⟩
      have hh : φ.1.comp (P q).toSubgroup.subtype = ψ.1.comp (P q).toSubgroup.subtype := by
        apply MonoidHom.eq_of_eqOn_dense (hg q)
        intro v hv
        exact congrArg Subtype.val (congrFun (congrFun he q) ⟨v, hv⟩)
      exact DFunLike.congr_fun hh u
    exact hl (iSup_sylow_family_eq_top P ▸ Subgroup.mem_top x)
  have hRank (q : I) : Group.rank (P q) ≤ (Nat.card Q).factorization q := by
    have hp : (q : ℕ).Prime := Nat.prime_of_mem_primeFactors q.property
    let : Fact (Nat.Prime (q : ℕ)) := ⟨hp⟩
    exact rank_le_of_card_prime_pow (P q) hp (P q).card_eq_multiplicity
  calc
    _ ≤ Nat.card (∀ q : I, s q → B q) := Nat.card_le_card_of_injective f hf
    _ = ∏ q : I, Nat.card (B q) ^ Group.rank (P q) := by
      rw [Nat.card_pi]
      apply Finset.prod_congr rfl
      intro q _
      have hc : Nat.card (s q) = Group.rank (P q) := by
        simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hs q
      rw [Nat.card_fun, hc]
    _ ≤ _ := Finset.prod_le_prod fun q _ =>
      Nat.pow_le_pow_right Nat.card_pos (hRank q)

/-- Conjugation puts the image of a fixed source Sylow subgroup in a
fixed Sylow subgroup of the target. -/
theorem exists_conj_normalized_sylow_action {Q A : Type*} [Group Q] [Group A] [Finite A]
    {p : ℕ} [Fact p.Prime] (P : Sylow p Q) (T : Sylow p A) (φ : Q →* A) :
    ∃ a : A, ∀ x : P, a * φ x * a⁻¹ ∈ T := by
  obtain ⟨ψ, e, he⟩ :=
    exists_conj_hom_into_sylow P.isPGroup' T (φ.comp P.toSubgroup.subtype)
  refine ⟨e, fun x => ?_⟩
  change (MulAut.conj e) (φ x) ∈ T.toSubgroup
  have hx := DFunLike.congr_fun he x
  change (ψ x : A) = (MulAut.conj e) (φ x) at hx
  rw [← hx]
  exact (ψ x).property

/-- After fixing the Sylow p image, its generating images use values in T
and the other Sylow generating images use values in the full target. -/
theorem card_sylow_normalized_actions_le {Q A : Type*} [Group Q] [Finite Q]
    [Group A] [Finite A] {p : ℕ} [Fact p.Prime] (P : Sylow p Q) (T : Sylow p A) :
    Nat.card {φ : Q →* A // ∀ x : P, φ x ∈ T} ≤
      Nat.card T ^ (Nat.card Q).factorization p *
        Nat.card A ^ (∑ q ∈ (Nat.card Q).primeFactors.erase p, (Nat.card Q).factorization q) := by
  classical
  let I := (Nat.card Q).primeFactors
  let R (q : I) : Sylow q Q :=
    if h : (q : ℕ) = p then h.symm ▸ P
    else
      let : Fact (Nat.Prime (q : ℕ)) := ⟨Nat.prime_of_mem_primeFactors q.property⟩
      default
  let B (q : I) : Subgroup A := if (q : ℕ) = p then T.toSubgroup else ⊤
  let X := {φ : Q →* A // ∀ x : P, φ x ∈ T}
  let Y := {φ : Q →* A // ∀ q (x : R q), φ x ∈ B q}
  have hY (φ : X) (q : I) : ∀ x : R q, φ.1 x ∈ B q := by
    rcases q with ⟨q, hq⟩
    by_cases hqp : q = p
    · subst q
      simpa [R, B] using (show ∀ x : P, φ.1 x ∈ T.toSubgroup from φ.2)
    · intro x
      simp [B, hqp]
  let f (φ : X) : Y := ⟨φ.1, hY φ⟩
  have hf : Function.Injective f := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : Y => z.1) he)
  let : Finite Y := Finite.of_injective (fun y : Y => (y.1 : Q → A))
    (fun x y h => Subtype.ext (DFunLike.coe_injective h))
  have hB (q : I) : Nat.card (B q) = if (q : ℕ) = p then Nat.card T else Nat.card A := by
    by_cases h : (q : ℕ) = p
    · simp [B, h]
    · simp [B, h]
  calc
    _ ≤ Nat.card Y := Nat.card_le_card_of_injective f hf
    _ ≤ ∏ q : I, Nat.card (B q) ^ (Nat.card Q).factorization q :=
      card_hom_le_prod_of_sylow_restrictions R B
    _ = ∏ q ∈ I,
        (if q = p then Nat.card T else Nat.card A) ^ (Nat.card Q).factorization q := by
      simp_rw [hB]
      exact Finset.prod_coe_sort I (fun q =>
        (if q = p then Nat.card T else Nat.card A) ^ (Nat.card Q).factorization q)
    _ = _ := by
      by_cases hp : p ∈ I
      · rw [← Finset.mul_prod_erase I _ hp, ite_eq_left rfl, ← Finset.prod_pow_eq_pow_sum]
        congr 1
        apply Finset.prod_congr rfl
        intro q hq
        simp only [ite_eq_right (Finset.ne_of_mem_erase hq)]
      · rw [Finset.erase_eq_of_notMem hp, show (Nat.card Q).factorization p = 0 from
          Finsupp.notMem_support_iff.mp hp, pow_zero, one_mul, ← Finset.prod_pow_eq_pow_sum]
        apply Finset.prod_congr rfl
        intro q hq
        have hqp : q ≠ p := fun he => hp (he ▸ hq)
        simp only [ite_eq_right hqp]

end Erdos1160

/-- info: 'Erdos1160.card_hom_le_prod_of_sylow_restrictions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_hom_le_prod_of_sylow_restrictions
