module

public import Erdos1160.SylowNormalizerSocleRemainder
public import Erdos1160.ProjectiveLinearTwoOrder

import Erdos1160.CharacteristicSocle

/-!
# An order 6072 group in the Sylow normalizer profile count
-/

@[expose] public section

open scoped MatrixGroups

namespace Erdos1160

/-- A finite nonabelian simple group realizes its singleton socle profile. -/
theorem hasProductSocleProfile_singleton_of_simple (S : FiniteGrp.{0})
    [IsSimpleGroup S] (hn : ¬ IsMulCommutative S) :
    HasProductSocleProfile (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H)
      (fun _ : Fin 1 => Nat.card S) S := by
  have hs : socle S = ⊤ := socle_eq_top_of_no_proper_characteristic S fun H _ =>
    IsSimpleGroup.eq_bot_or_eq_top_of_normal H
  refine ⟨fun _ => S, fun _ => ⟨rfl, inferInstance, hn⟩, ?_,
    ⟨((MulEquiv.subgroupCongr hs).trans Subgroup.topEquiv).trans
      (MulEquiv.funUnique (Fin 1) S).symm⟩⟩
  intro N hN hsol
  refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal N).resolve_right fun he => ?_
  subst N
  have hsolS := Group.isSolvable_of_surjective (f := (Subgroup.topEquiv (G := S)).toMonoidHom)
    (Subgroup.topEquiv (G := S)).surjective
  exact hn ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hsolS⟩⟩

/-- Each nontrivial projection of the socle of a simple group is an isomorphism. -/
private theorem simple_product_socle_profile_orders {k : ℕ} {s : Fin k → ℕ}
    {S : FiniteGrp.{0}} [IsSimpleGroup S]
    (h : HasProductSocleProfile (fun H => IsSimpleGroup H ∧ ¬ IsMulCommutative H) s S) :
    k = 1 ∧ ∀ i, s i = Nat.card S := by
  classical
  obtain ⟨F, hF, _, ⟨e⟩⟩ := h
  have hs : socle S = ⊤ := socle_eq_top_of_no_proper_characteristic S fun H _ =>
    IsSimpleGroup.eq_bot_or_eq_top_of_normal H
  let v := ((Subgroup.topEquiv (G := S)).symm.trans (MulEquiv.subgroupCongr hs.symm)).trans e
  have he (i : Fin k) : Nat.card (F i) = Nat.card S := by
    let : IsSimpleGroup (F i) := (hF i).2.1
    let f := (Pi.evalMonoidHom (fun j => (F j : Type)) i).comp v.toMonoidHom
    have hsur : Function.Surjective f := (Function.surjective_eval i).comp v.surjective
    have hinj : Function.Injective f := by
      apply f.ker_eq_bot_iff.mp
      refine (IsSimpleGroup.eq_bot_or_eq_top_of_normal f.ker).resolve_right fun hf => ?_
      obtain ⟨y, hy⟩ := exists_ne (1 : F i)
      obtain ⟨x, hx⟩ := hsur y
      exact hy (hx.symm.trans (show f x = 1 by rw [MonoidHom.ker_eq_top_iff.mp hf]; rfl))
    exact (Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsur⟩)).symm
  have hk : Nat.card S = (Nat.card S) ^ k :=
    (Nat.card_congr v.toEquiv).trans (by simp [Nat.card_pi, he])
  have hS : 1 < Nat.card S := Finite.one_lt_card
  refine ⟨?_, fun i => (hF i).1.symm.trans (he i)⟩
  rcases k with _ | k
  · simp at hk
    omega
  · by_contra! hne
    have hlt := Nat.pow_lt_pow_right hS (show 1 < k+1 by omega)
    rw [pow_one, ← hk] at hlt
    exact (Nat.lt_irrefl _ hlt)

/-- A simple group can meet a terminal budget only if its own census entry fits. -/
theorem census_le_budget_of_simple_low_cost_profile (T : ℕ → ℕ) (b : ℕ)
    {S : FiniteGrp.{0}} [IsSimpleGroup S] (h : HasLowCostSocleProfileWith T b S) :
    T (Nat.card S) ≤ 2 ^ b * chiefFactorWeight (Nat.card S) := by
  obtain ⟨G, ⟨e⟩, hG⟩ := h
  let : IsSimpleGroup G := e.symm.isSimpleGroup
  have hcard := Nat.card_congr e.toEquiv
  rw [hcard]
  obtain ⟨j, s, hcost, hprofile⟩ := hG.resolve_left (Finite.one_lt_card (α := G)).ne'
  obtain ⟨hk, ht⟩ := simple_product_socle_profile_orders hprofile
  have hs : socleProfileFactorOrder s = fun _ => Nat.card G := funext ht
  have hpos : 0 < Nat.card G := Nat.card_pos
  rw [hs] at hcost
  simpa [socleTupleCostWith, hk, Nat.div_self hpos] using hcost

/-- The actual projective group over the field of 23 elements meets the new profile cutoff. -/
theorem exists_simple_order6072_with_sylowNormalizer_profile :
    ∃ S : FiniteGrp.{0}, Nat.card S = 6072 ∧ IsSimpleGroup S ∧ ¬ IsMulCommutative S ∧
      HasLowCostSocleProfileWith sylowNormalizerSimpleCensus (binaryLightSocleBits 256) S ∧
      ¬ HasLowCostSocleProfileWith sylowCosetSimpleCensus (binaryLightSocleBits 256) S := by
  let : Fact (Nat.Prime 23) := ⟨by decide⟩
  let S := FiniteGrp.of (PSL(2, ZMod 23))
  have hF : 4 ≤ Nat.card (ZMod 23) := by rw [Nat.card_zmod]; decide
  let : IsSimpleGroup S := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple hF
  have hS : Nat.card S = 6072 := by
    have h := card_projective_linear_two_mul_denominator (ZMod 23)
    rw [Nat.card_zmod] at h
    change Nat.card (PSL(2, ZMod 23)) = 6072
    omega
  have hn : ¬ IsMulCommutative S := by
    intro hc
    have h := Group.is_simple_iff_prime_card.mp (inferInstance : IsSimpleGroup S)
    rw [hS] at h
    have ht := (Nat.prime_dvd_prime_iff_eq Nat.prime_two h).mp (by decide : 2 ∣ 6072)
    omega
  refine ⟨S, hS, inferInstance, hn, ?_, ?_⟩
  rotate_left
  · intro hold
    have hle := census_le_budget_of_simple_low_cost_profile _ _ hold
    rw [hS] at hle
    have hgt := socleTupleCostWith_sylowCoset_6072_gt
    simp [socleTupleCostWith] at hgt
    exact (not_lt_of_ge hle) hgt
  refine ⟨S, ⟨MulEquiv.refl S⟩, Or.inr ?_⟩
  rw [hS]
  let j : Fin (6072 : ℕ).primeFactorsList.length := ⟨0, by decide +kernel⟩
  let s : Fin (j.val+1) → Fin 6072 := fun _ => ⟨6071, by decide⟩
  refine ⟨j, s, socleTupleCostWith_sylowNormalizer_6072_le, ?_⟩
  simpa only [hS] using hasProductSocleProfile_singleton_of_simple S hn

end Erdos1160
