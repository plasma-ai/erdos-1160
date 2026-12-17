module

public import Erdos1160.SylowSevenInversion

import all Erdos1160.PrimeNormalizerAction
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Involution incidences for an even Sylow seven action of degree 36

An even involution centralizing a Sylow seven subgroup centralizes exactly
seven others. If each Sylow seven centralizer is even, counting these
incidences by the involutions and by the Sylow subgroups gives a contradiction.
-/

@[expose] public section

open Equiv Finset MulAction

namespace Erdos1160

private theorem odd_card_involutions_of_even_card {G : Type*} [Group G] [Finite G]
    (hG : 2 ∣ Nat.card G) : Odd (Nat.card {x : G // orderOf x = 2}) := by
  classical
  let : Fintype G := Fintype.ofFinite G
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let ι : Perm G := Equiv.inv G
  have hι : ι ^ 2 = 1 := by
    ext x
    simp [ι, pow_two, Perm.mul_apply]
  have hm : Nat.card (Function.fixedPoints ι) ≡ Nat.card G [MOD 2] := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Perm.card_fixedPoints,
      Perm.sum_cycleType, ← Finset.card_compl]
    exact Perm.card_compl_support_modEq (p := 2) (n := 1) hι
  let A : Set G := {x | orderOf x = 2}
  have hf : Function.fixedPoints ι = A ∪ {1} := by
    ext x
    change x⁻¹ = x ↔ orderOf x = 2 ∨ x = 1
    constructor
    · intro hx
      have hs : x ^ 2 = 1 := by
        rw [pow_two, ← eq_inv_iff_mul_eq_one]
        exact hx.symm
      rcases (Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one hs) with h | h
      · exact Or.inr (orderOf_eq_one_iff.mp h)
      · exact Or.inl h
    · rintro (h | rfl)
      · symm
        apply eq_inv_iff_mul_eq_one.mpr
        simpa only [← pow_two, ← h] using pow_orderOf_eq_one x
      · simp
  have hd : Disjoint A ({1} : Set G) := by
    rw [Set.disjoint_left]
    rintro x hx rfl
    exact (by decide : (1 : ℕ) ≠ 2) (orderOf_one.symm.trans hx)
  rw [hf, Nat.card_coe_set_eq, Set.ncard_union_eq hd, Set.ncard_singleton,
    ← Nat.card_coe_set_eq] at hm
  change (Nat.card A + 1) % 2 = Nat.card G % 2 at hm
  rw [Nat.mod_eq_zero_of_dvd hG] at hm
  change Odd (Nat.card A)
  exact Nat.odd_iff.mpr (by omega)

private theorem centralizer_or_inverts_of_involution {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 7)] (P : Subgroup G) (hP : Nat.card P = 7) {t : G} (ht : orderOf t = 2)
    (htN : t ∈ Subgroup.normalizer (P : Set G)) :
    t ∈ Subgroup.centralizer (P : Set G) ∨ ∀ x : P, t * (x : G) = (x : G)⁻¹ * t := by
  let u : Subgroup.normalizer (P : Set G) := ⟨t, htN⟩
  have hu : u ^ 2 = 1 := Subtype.ext (ht ▸ pow_orderOf_eq_one t)
  have hsq : P.normalizerMonoidHom u ^ 2 = 1 := by rw [← map_pow, hu, map_one]
  rcases aut_eq_id_or_inv_of_prime_card hP (P.normalizerMonoidHom u) hsq with h | h
  · left
    have hk : u ∈ P.normalizerMonoidHom.ker := MonoidHom.mem_ker.mpr h
    rwa [Subgroup.normalizerMonoidHom_ker] at hk
  · right
    intro x
    have hx : t * (x : G) * t⁻¹ = (x : G)⁻¹ := congrArg Subtype.val (h x)
    exact mul_inv_eq_iff_eq_mul.mp hx

private theorem fixedBy_card_eight_of_centralizing_even_involution {G : Type*}
    [Group G] [Finite G] [Fact (Nat.Prime 7)]
    [Fintype (Sylow 7 G)] [DecidableEq (Sylow 7 G)]
    (hdeg : Nat.card (Sylow 7 G) = 36)
    (hf : Function.Injective (MulAction.toPermHom G (Sylow 7 G)))
    (P : Sylow 7 G) {t : G} (ht : orderOf t = 2)
    (htP : t ∈ Subgroup.centralizer (P : Set G))
    (hsign : Perm.sign (MulAction.toPermHom G (Sylow 7 G) t) = 1) :
    Nat.card (fixedBy (Sylow 7 G) t) = 8 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let Ω := Sylow 7 G
  let f := MulAction.toPermHom G Ω
  let X : SubMulAction P Ω := ⟨fixedBy Ω t, fun a {Q} hQ => by
    apply mem_fixedBy.mpr
    change t • ((a : G) • Q) = (a : G) • Q
    rw [← mul_smul, (Subgroup.mem_centralizer_iff.mp htP a a.property).symm, mul_smul,
      mem_fixedBy.mp hQ]⟩
  have htfix : t • P = P :=
    Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.centralizer_le_normalizer _ htP)
  let p₀ : X := ⟨P, mem_fixedBy.mpr htfix⟩
  have hX : fixedPoints P X = {p₀} := by
    ext Q
    constructor
    · intro hQ
      have hfix : (Q : Ω) ∈ fixedPoints P Ω :=
        mem_fixedPoints.mpr fun a => congrArg Subtype.val (mem_fixedPoints.mp hQ a)
      rw [sylow_seven_fixedPoints_eq_singleton P] at hfix
      exact Set.mem_singleton_iff.mpr (Subtype.ext (Set.mem_singleton_iff.mp hfix))
    · intro hQ
      obtain rfl := Set.mem_singleton_iff.mp hQ
      have hfix : P ∈ fixedPoints P Ω := by
        rw [sylow_seven_fixedPoints_eq_singleton P]
        exact Set.mem_singleton P
      exact mem_fixedPoints.mpr fun a => Subtype.ext (mem_fixedPoints.mp hfix a)
  have hfixcard : Nat.card (fixedPoints P X) = 1 := by
    rw [hX, Nat.card_coe_set_eq, Set.ncard_singleton]
  have hmod := P.isPGroup'.card_modEq_card_fixedPoints X
  rw [hfixcard] at hmod
  change Nat.card (fixedBy Ω t) % 7 = 1 at hmod
  have hpow : (f t) ^ 2 = 1 := by
    rw [← map_pow, show t ^ 2 = 1 from ht ▸ pow_orderOf_eq_one t, map_one]
  have hcard : Fintype.card Ω = 36 := Nat.card_eq_fintype_card.symm.trans hdeg
  have hpar : Nat.card (fixedBy Ω t) ≡ 36 [MOD 2] := by
    change Nat.card (Function.fixedPoints (f t)) ≡ 36 [MOD 2]
    rw [Nat.card_eq_fintype_card, Perm.card_fixedPoints, Perm.sum_cycleType,
      ← Finset.card_compl, ← hcard]
    exact Perm.card_compl_support_modEq (p := 2) (n := 1) hpow
  have hEven : Even ((36 - Nat.card (fixedBy Ω t)) / 2) := by
    apply (neg_one_pow_eq_one_iff_even (by decide : (-1 : ℤˣ) ≠ 1)).mp
    change Perm.sign (f t) = 1 at hsign
    rw [Perm.sign_of_pow_two_eq_one hpow, hcard, ← Nat.card_eq_fintype_card] at hsign
    exact hsign
  have hproper : fixedBy Ω t ≠ Set.univ := by
    intro h
    have htone : t = 1 := by
      apply hf
      rw [map_one]
      apply Equiv.ext
      intro Q
      exact mem_fixedBy.mp (show Q ∈ fixedBy Ω t from h.symm ▸ Set.mem_univ Q)
    rw [htone, orderOf_one] at ht
    exact (by decide : (1 : ℕ) ≠ 2) ht
  have hlt := Set.ncard_lt_card hproper
  rw [← Nat.card_coe_set_eq, hdeg] at hlt
  change Nat.card (fixedBy Ω t) % 2 = 0 at hpar
  rw [even_iff_two_dvd] at hEven
  have htest : ∀ k : Fin 36, k.val % 7 = 1 → k.val % 2 = 0 →
      2 ∣ (36 - k.val) / 2 → k.val = 8 := by
    decide +kernel
  exact htest ⟨_, hlt⟩ hmod hpar hEven

/-- A faithful Sylow seven action of degree 36 cannot have even Sylow centralizers
inside a normal subgroup acting by even permutations. -/
theorem no_faithful_sylow_seven_action_degree_thirty_six_of_even_centralizers {G : Type*}
    [Group G] [Finite G] [Fact (Nat.Prime 7)]
    [Fintype (Sylow 7 G)] [DecidableEq (Sylow 7 G)]
    (hP : ∀ P : Sylow 7 G, Nat.card P = 7)
    (hdeg : Nat.card (Sylow 7 G) = 36)
    (hf : Function.Injective (MulAction.toPermHom G (Sylow 7 G)))
    (L : Subgroup G) [L.Normal]
    (hC : ∀ P : Sylow 7 G, 2 ∣ Nat.card (Subgroup.centralizer (P : Set G) ⊓ L : Subgroup G))
    (hsign : ∀ t : L, Perm.sign (MulAction.toPermHom G (Sylow 7 G) t) = 1) : False := by
  classical
  let Ω := Sylow 7 G
  let I := {t : G // orderOf t = 2 ∧ t ∈ L}
  let C (P : Ω) := Subgroup.centralizer (P : Set G) ⊓ L
  let col (P : Ω) := {t : C P // orderOf t = 2}
  let row (t : I) := {P : Ω // (t : G) ∈ C P}
  let swap : (Σ P : Ω, col P) ≃ Σ t : I, row t :=
    { toFun := fun ⟨P, t⟩ => ⟨⟨t.val.val, (Subgroup.orderOf_coe t.val).trans t.property, t.val.property.2⟩,
        P, t.val.property⟩
      invFun := fun ⟨t, P⟩ => ⟨P.val, ⟨t.val, P.property⟩,
        (Subgroup.orderOf_coe _).symm.trans t.property.1⟩
      left_inv := by rintro ⟨P, t⟩; rfl
      right_inv := by rintro ⟨t, P⟩; rfl }
  have hrow (t : I) : 8 ∣ Nat.card (row t) := by
    by_cases h : Nonempty (row t)
    · obtain ⟨⟨P, htP⟩⟩ := h
      have hcard := fixedBy_card_eight_of_centralizing_even_involution hdeg hf P t.property.1
        htP.1 (hsign ⟨t.val, t.property.2⟩)
      have he (Q : Ω) : (t : G) ∈ C Q ↔ Q ∈ fixedBy Ω (t : G) := by
        constructor
        · intro hQ
          exact mem_fixedBy.mpr (Sylow.smul_eq_iff_mem_normalizer.mpr
            (Subgroup.centralizer_le_normalizer _ hQ.1))
        · intro hQ
          rcases centralizer_or_inverts_of_involution Q.toSubgroup (hP Q) t.property.1
            (Sylow.smul_eq_iff_mem_normalizer.mp (mem_fixedBy.mp hQ)) with hcent | hinv
          · exact ⟨hcent, t.property.2⟩
          · have hle := sylow_seven_fixedBy_card_le_six_of_inversion hP hdeg Q
              (mem_fixedBy.mp hQ) hinv
            omega
      have h := Nat.card_congr ((Equiv.refl Ω).subtypeEquiv he)
      change Nat.card (row t) = Nat.card (fixedBy Ω (t : G)) at h
      rw [h, hcard]
    · let : IsEmpty (row t) := not_nonempty_iff.mp h
      rw [Nat.card_of_isEmpty]
      exact dvd_zero _
  let P : Ω := default
  have hcol (Q : Ω) : Nat.card (col Q) = Nat.card (col P) := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G P Q
    let e := MulAut.conj g
    have hcent (x : G) : x ∈ Subgroup.centralizer (P : Set G) ↔
        e x ∈ Subgroup.centralizer (Q : Set G) := by
      rw [Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
      have hmem (y : G) : y ∈ (P : Set G) ↔ e y ∈ (Q : Set G) := by
        rw [← hg, Sylow.coe_smul]
        exact Set.smul_mem_smul_set_iff.symm
      constructor
      · intro hx y hy
        obtain ⟨z, rfl⟩ := e.surjective y
        rw [← map_mul, ← map_mul, hx z ((hmem z).mpr hy)]
      · intro hx y hy
        apply e.injective
        rw [map_mul, map_mul, hx (e y) ((hmem y).mp hy)]
    have hL (x : G) : x ∈ L ↔ e x ∈ L := by
      constructor
      · intro hx
        exact (inferInstance : L.Normal).conj_mem x hx g
      · intro hx
        have h := (inferInstance : L.Normal).conj_mem (e x) hx g⁻¹
        change g⁻¹ * (g * x * g⁻¹) * (g⁻¹)⁻¹ ∈ L at h
        simpa only [inv_inv, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right] using h
    let f : C P ≃ C Q := e.toEquiv.subtypeEquiv fun x => and_congr (hcent x) (hL x)
    have hf (x : C P) : orderOf x = 2 ↔ orderOf (f x : C Q) = 2 := by
      rw [← Subgroup.orderOf_coe, ← Subgroup.orderOf_coe]
      change orderOf (x : G) = 2 ↔ orderOf (e (x : G)) = 2
      rw [e.orderOf_eq]
    exact (Nat.card_congr (f.subtypeEquiv hf)).symm
  let : Fintype I := Fintype.ofFinite I
  have hrows : 8 ∣ Nat.card (Σ t : I, row t) := by
    rw [Nat.card_sigma]
    exact Finset.dvd_sum fun t _ => hrow t
  have hcols : Nat.card (Σ Q : Ω, col Q) = 36 * Nat.card (col P) := by
    rw [Nat.card_sigma]
    simp only [hcol, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card (α := Ω)]
    exact congrArg (fun n : ℕ => n * Nat.card (col P)) hdeg
  have hdiv := (Nat.card_congr swap).symm ▸ hrows
  rw [hcols] at hdiv
  have hodd := odd_card_involutions_of_even_card (hC P)
  change Odd (Nat.card (col P)) at hodd
  rw [Nat.odd_iff] at hodd
  omega

end Erdos1160

/--
info: 'Erdos1160.no_faithful_sylow_seven_action_degree_thirty_six_of_even_centralizers' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.no_faithful_sylow_seven_action_degree_thirty_six_of_even_centralizers
