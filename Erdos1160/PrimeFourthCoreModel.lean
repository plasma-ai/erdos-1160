module

public import Erdos1160.SolvablePrimeFrattiniCore
public import Erdos1160.SolvablePrimePowerCore

import Erdos1160.External.Burnside.Burnside
import Erdos1160.GeneralLinearGroupBlockDiagonal
import Erdos1160.SolvableGLTwoSylow

/-!
# The odd Sylow core at odd part a fourth power of a prime
-/

@[expose] public section

namespace Erdos1160

local instance primeFourthCoreModelPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem sylow_normal_of_core_linear_degree_le_two
    {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {p d : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (S : Sylow p G) (hd : d ≤ 2)
    (f : G ⧸ S.normalCore →* Matrix.GeneralLinearGroup (Fin d) (ZMod p))
    (hf : Function.Injective f) : S.toSubgroup.Normal := by
  let j := (generalLinearGroupEmbed (ZMod p) hd).comp f
  have hj : Function.Injective j := (generalLinearGroupEmbed_injective (ZMod p) hd).comp hf
  let q := QuotientGroup.mk' S.normalCore
  let k := j.rangeRestrict.comp q
  have hk : Function.Surjective k := j.rangeRestrict_surjective.comp
    (QuotientGroup.mk'_surjective S.normalCore)
  have hker : k.ker = S.normalCore := by
    change (j.rangeRestrict.comp q).ker = S.normalCore
    rw [MonoidHom.ker_comp_of_injective q j.rangeRestrict
      (MonoidHom.rangeRestrict_injective_iff.mpr hj), QuotientGroup.ker_mk']
  let : Group.IsSolvable j.range := Group.isSolvable_of_surjective hk
  let T := S.mapSurjective hk
  have hT : T.toSubgroup.Normal := sylow_normal_of_solvable_gl_two hp5 j.range T
  have hcomap : (T.toSubgroup.comap k).Normal := hT.comap k
  change ((S.toSubgroup.map k).comap k).Normal at hcomap
  rwa [Subgroup.comap_map_eq_self (hker.symm ▸ S.normalCore_le)] at hcomap

/-- For a normal odd Sylow subgroup in the binary core quotient, the
quotient acts as a split extension of the self-centralizing odd Hall
subgroup by a nontrivial binary complement. -/
theorem prime_fourth_normal_core_model {G : Type*} [Group G] [Finite G]
    {p a : ℕ} [Fact p.Prime] (P : Sylow 2 G) (hp2 : p ≠ 2)
    (hG : Nat.card G = 2 ^ a * p ^ 4) (hP : ¬ P.toSubgroup.Normal)
    (S : Sylow p (G ⧸ P.normalCore)) (hS : S.toSubgroup.Normal) :
    ∃ u, 1 ≤ u ∧ u ≤ a ∧ Nat.card P.normalCore = 2 ^ (a - u) ∧
      Nat.card (G ⧸ P.normalCore) = 2 ^ u * p ^ 4 ∧
      Nat.card S = p ^ 4 ∧
      Subgroup.centralizer (S.toSubgroup : Set (G ⧸ P.normalCore)) ≤ S.toSubgroup := by
  have hp : p.Prime := Fact.out
  let : Group.IsSolvable G := burnside_solvable hG
  have hodd : Odd (p ^ 4) := (hp.odd_of_ne_two hp2).pow
  let Q := G ⧸ P.normalCore
  obtain ⟨u, hua, hQ, T, _, _, _, hcentral⟩ :=
    exists_selfCentralizing_prime_core_of_solvable_sylow_two_core_quotient P hp2 hG
  let : Unique (Sylow p Q) := Sylow.unique_of_normal S hS
  have hTS : T = S := Subsingleton.elim _ _
  let : S.toSubgroup.Normal := hS
  rw [hTS, S.toSubgroup.normalCore_eq_self] at hcentral
  have hnd : ¬ p ∣ 2 ^ u := fun hd =>
    hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one)
  have hSCard := (sylow_card_index_of_card_eq_prime_pow_mul S
    (hQ.trans (mul_comm _ _)) hnd).1
  have hu : 1 ≤ u := by
    by_contra! hu
    have hzero : u = 0 := by omega
    have hi := P.normalCore.index_eq_card.trans hQ
    rw [hzero, pow_zero, one_mul] at hi
    have hindex := (sylow_card_index_of_card_eq_prime_pow_mul P hG hodd.not_two_dvd_nat).2
    have he := Subgroup.eq_of_index_dvd_index P.normalCore_le (by rw [hi, hindex])
    exact hP (he ▸ (inferInstance : P.normalCore.Normal))
  have hK : Nat.card P.normalCore = 2 ^ (a - u) := by
    have hprod := P.normalCore.card_mul_index
    rw [P.normalCore.index_eq_card, hQ, hG, ← mul_assoc] at hprod
    have hpow := Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 4) hprod
    rw [← Nat.sub_add_cancel hua, pow_add] at hpow
    exact Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos u) hpow
  exact ⟨u, hu, hua, hK, hQ, hSCard, hcentral⟩

/-- At odd part `p ^ 4` for `p ≥ 5`, a nonnormal Sylow `p` subgroup of the
binary core quotient has an elementary abelian normal core of order
`p ^ 3`. The quotient by that odd core acts faithfully in dimension three,
has order `2 ^ u * p`, and has trivial normal `p` core. -/
theorem prime_fourth_core_model_cases {G : Type*} [Group G] [Finite G]
    {p a : ℕ} [Fact p.Prime] (P : Sylow 2 G) (hp5 : 5 ≤ p)
    (hG : Nat.card G = 2 ^ a * p ^ 4) :
    ∃ u ≤ a, Nat.card (G ⧸ P.normalCore) = 2 ^ u * p ^ 4 ∧
      ∃ S : Sylow p (G ⧸ P.normalCore),
        Subgroup.centralizer (S.normalCore : Set (G ⧸ P.normalCore)) ≤ S.normalCore ∧
        (S.toSubgroup.Normal ∨
          (Nat.card S.normalCore = p ^ 3 ∧
            Nonempty (S.normalCore ≃* Multiplicative (Fin 3 → ZMod p)) ∧
            Nat.card ((G ⧸ P.normalCore) ⧸ S.normalCore) = 2 ^ u * p ∧
            (∀ N : Subgroup ((G ⧸ P.normalCore) ⧸ S.normalCore),
              N.Normal → IsPGroup p N → N = ⊥) ∧
            ∃ f : (G ⧸ P.normalCore) ⧸ S.normalCore →*
              Matrix.GeneralLinearGroup (Fin 3) (ZMod p), Function.Injective f)) := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  let : Group.IsSolvable G := burnside_solvable hG
  let Q := G ⧸ P.normalCore
  obtain ⟨u, hua, hQ, S, r, hr4, hR, hc⟩ :=
    exists_selfCentralizing_prime_core_of_solvable_sylow_two_core_quotient P hp2 hG
  refine ⟨u, hua, hQ, S, hc, ?_⟩
  by_cases hSn : S.toSubgroup.Normal
  · exact Or.inl hSn
  have hnd : ¬ p ∣ 2 ^ u := fun hd =>
    hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one)
  have hS := (sylow_card_index_of_card_eq_prime_pow_mul S (hQ.trans (mul_comm _ _)) hnd).1
  have hr3 : r ≤ 3 := by
    by_contra! h
    have he : r = 4 := by omega
    have hRS : S.normalCore = S.toSubgroup :=
      Subgroup.eq_of_le_of_card_ge S.normalCore_le (by rw [hS, hR, he])
    exact hSn (hRS ▸ (inferInstance : S.normalCore.Normal))
  obtain ⟨d, ⟨e⟩, f, hf⟩ := exists_sylowCore_frattini_gl_embedding S hc
  have hd : d ≤ r := by
    have hdiv := prime_frattini_dimension_dvd_card e
    rw [hR] at hdiv
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdiv
  have hlow : 3 ≤ d := by
    by_contra! h
    exact hSn (sylow_normal_of_core_linear_degree_le_two hp5 S (by omega) f hf)
  have hr : r = 3 := by omega
  have he : d = 3 := by omega
  subst d
  have hcardR : Nat.card S.normalCore = p ^ 3 := hr ▸ hR
  have hcardF : Nat.card (S.normalCore ⧸ frattini S.normalCore) = p ^ 3 := by
    rw [Nat.card_congr e.toEquiv]
    change Nat.card (Fin 3 → ZMod p) = _
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hPhi : frattini S.normalCore = ⊥ := by
    have h := (frattini S.normalCore).card_eq_card_quotient_mul_card_subgroup
    rw [hcardF, hcardR] at h
    apply Subgroup.eq_bot_of_card_eq
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3) (h.symm.trans (mul_one _).symm)
  have hqR : Nat.card (Q ⧸ S.normalCore) = 2 ^ u * p := by
    have h := S.normalCore.card_eq_card_quotient_mul_card_subgroup
    rw [hcardR, hQ, show p ^ 4 = p * p ^ 3 by rw [pow_succ']] at h
    exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos 3) (by simpa only [mul_assoc] using h.symm)
  refine Or.inr ⟨hcardR, ⟨?_⟩, hqR, ?_, f, hf⟩
  · exact ((QuotientGroup.quotientBot : S.normalCore ⧸ (⊥ : Subgroup S.normalCore) ≃*
      S.normalCore).symm.trans (QuotientGroup.quotientMulEquivOfEq hPhi.symm)).trans e
  · intro N hN hpN
    let : N.Normal := hN
    exact normal_pgroup_eq_bot_sylowCore_quotient S N hpN

end Erdos1160

/-- info: 'Erdos1160.prime_fourth_normal_core_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.prime_fourth_normal_core_model

/-- info: 'Erdos1160.prime_fourth_core_model_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.prime_fourth_core_model_cases
