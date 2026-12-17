module

public import Erdos1160.FifteenExtensionReduction
import Erdos1160.BinaryFrattiniOddActions
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# A central involution in nonsolvable groups of order 480

The Sylow two core has order four or eight. Its center is characteristic,
and conjugation on it factors through the alternating or symmetric quotient
on five points. The image of that action is a two-group, so a central
involution follows from the fixed-point count modulo two.
-/

@[expose] public section

open Equiv MulAction Subgroup

namespace Erdos1160

local instance order480CenterPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem five_not_dvd_card_mulAut_of_two_group_dvd_eight {G : Type*} [Group G]
    [Finite G] (hG : IsPGroup 2 G) (hcard : Nat.card G ∣ 8) :
    ¬ 5 ∣ Nat.card (MulAut G) := by
  have hrank := (frattini G).card_quotient_dvd_card.trans hcard
  rw [card_frattini_quotient_two_pow_rank hG] at hrank
  have hrank : Group.rank G ≤ 3 :=
    (Nat.pow_dvd_pow_iff_le_right Nat.prime_two.one_lt).mp hrank
  intro h
  have hdiv := odd_prime_pow_dvd_glCard_of_dvd_mulAut hG Nat.prime_five (by decide)
    (t := 1) (by simpa only [pow_one] using h)
  generalize Group.rank G = d at hrank hdiv
  interval_cases d <;> exact (by decide +kernel : ¬ _ ∣ _) hdiv

private theorem alternating_five_hom_eq_one {A : Type*} [Group A] [Finite A]
    (f : alternatingGroup (Fin 5) →* A) (hA : ¬ 5 ∣ Nat.card A)
    (a : alternatingGroup (Fin 5)) : f a = 1 := by
  rcases Subgroup.Normal.eq_bot_or_eq_top f.ker with h | h
  · have hcard : Nat.card (alternatingGroup (Fin 5)) = 60 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]
      decide
    have hdvd := Subgroup.card_dvd_of_injective f ((MonoidHom.ker_eq_bot_iff f).mp h)
    rw [hcard] at hdvd
    exact (hA ((by decide : 5 ∣ 60).trans hdvd)).elim
  · exact MonoidHom.mem_ker.mp (h.symm ▸ Subgroup.mem_top a)

private theorem symmetric_five_range_isPGroup {A : Type*} [Group A] [Finite A]
    (f : Perm (Fin 5) →* A) (hA : ¬ 5 ∣ Nat.card A) : IsPGroup 2 f.range := by
  have hle : alternatingGroup (Fin 5) ≤ f.ker := by
    intro x hx
    exact MonoidHom.mem_ker.mpr
      (alternating_five_hom_eq_one (f.comp (alternatingGroup (Fin 5)).subtype) hA ⟨x, hx⟩)
  have hdiv : f.ker.index ∣ 2 := by
    rw [← alternatingGroup.index_eq_two (α := Fin 5)]
    exact Subgroup.index_dvd_of_le hle
  rw [Subgroup.index_ker] at hdiv
  rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h | h
  · exact IsPGroup.of_card (n := 0) h
  · exact IsPGroup.of_card (n := 1) h

private theorem exists_central_two_of_conjugation_range {G : Type*} [Group G] [Finite G]
    (Z : Subgroup G) [Z.Normal] (hZ : 2 ∣ Nat.card Z)
    (hact : IsPGroup 2 (MulAut.conjNormal (H := Z)).range) :
    ∃ L : Subgroup G, L ≤ center G ∧ Nat.card L = 2 := by
  let R := (MulAut.conjNormal (H := Z)).range
  let F := FixedPoints.subgroup R Z
  have hF : 2 ∣ Nat.card F :=
    Nat.modEq_zero_iff_dvd.mp ((hact.card_modEq_card_fixedPoints Z).symm.trans hZ.modEq_zero_nat)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := F) 2 hF
  let z : G := ((x : Z) : G)
  have hz : z ∈ center G := by
    rw [mem_center_iff]
    intro g
    have hfix := (mem_fixedPoints.mp x.property)
      (⟨_, ⟨g, rfl⟩⟩ : R)
    change MulAut.conjNormal (H := Z) g (x : Z) = (x : Z) at hfix
    have hconj : g * z * g⁻¹ = z := congrArg (fun y : Z => (y : G)) hfix
    exact mul_inv_eq_iff_eq_mul.mp hconj
  exact ⟨zpowers z, zpowers_le.mpr hz, (Nat.card_zpowers z).trans
    ((Subgroup.orderOf_coe (x : Z)).trans ((Subgroup.orderOf_coe x).trans hx))⟩

private theorem center_range_of_small_two_kernel {G : Type*} [Group G] [Finite G]
    (K : Subgroup G) [K.Normal] (hKpg : IsPGroup 2 K) (hKdiv : Nat.card K ∣ 8)
    (hQ : Nonempty ((G ⧸ K) ≃* alternatingGroup (Fin 5)) ∨
      Nonempty ((G ⧸ K) ≃* Perm (Fin 5))) :
    IsPGroup 2 (MulAut.conjNormal (H := (center K).map K.subtype)).range := by
  let Z := (center K).map K.subtype
  let f := MulAut.conjNormal (H := Z)
  have hker : K ≤ f.ker := by
    intro k hk
    apply MonoidHom.mem_ker.mpr
    ext x
    obtain ⟨z, hz, hz'⟩ := x.property
    have hc : k * (z : G) = (z : G) * k :=
      congrArg (fun y : K => (y : G)) ((mem_center_iff.mp hz) (⟨k, hk⟩ : K))
    change (z : G) = (x : G) at hz'
    change k * (x : G) * k⁻¹ = (x : G)
    rw [← hz', mul_inv_eq_iff_eq_mul]
    exact hc
  let a := QuotientGroup.lift K f hker
  have hrange : f.range = a.range := by
    ext x
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨QuotientGroup.mk' K g, rfl⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective K q
      exact ⟨g, rfl⟩
  let : Finite (MulAut Z) :=
    Finite.of_injective (fun e : MulAut Z => (e : Z → Z)) DFunLike.coe_injective
  let eZ := (center K).equivMapOfInjective K.subtype K.subtype_injective
  have hZpg := (hKpg.to_subgroup (center K)).of_equiv eZ
  have hZdiv : Nat.card Z ∣ 8 := by
    rw [← Nat.card_congr eZ.toEquiv]
    exact (center K).card_subgroup_dvd_card.trans hKdiv
  have hAut := five_not_dvd_card_mulAut_of_two_group_dvd_eight hZpg hZdiv
  change IsPGroup 2 f.range
  rw [hrange]
  rcases hQ with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · have ha (q : G ⧸ K) : a q = 1 := by
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
        alternating_five_hom_eq_one (a.comp e.symm.toMonoidHom) hAut (e q)
    have hr : a.range = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨q, rfl⟩
      exact Subgroup.mem_bot.mpr (ha q)
    exact IsPGroup.of_card (n := 0) (hr.symm ▸ Subgroup.card_bot)
  · let b := a.comp e.symm.toMonoidHom
    have hr : b.range = a.range := by
      rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr e.symm.surjective, Subgroup.map_top]
    exact hr ▸ symmetric_five_range_isPGroup b hAut

/-- A nonsolvable group of order 480 contains a central subgroup of order two. -/
theorem exists_central_two_of_nonsolvable_order_four_hundred_eighty {G : Type*}
    [Group G] [Finite G] (hG : Nat.card G = 480) (hn : ¬ Group.IsSolvable G) :
    ∃ L : Subgroup G, L ≤ center G ∧ Nat.card L = 2 := by
  let P : Sylow 2 G := default
  let K := P.normalCore
  have hQ := nonsolvable_sylow_core_mulEquiv_alternating_or_symmetric_five P (a := 5) hG hn
  have hQcard : Nat.card (G ⧸ K) = 60 ∨ Nat.card (G ⧸ K) = 120 := by
    rcases hQ with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · left
      rw [Nat.card_congr e.toEquiv, nat_card_alternatingGroup, Nat.card_fin]
      decide
    · right
      rw [Nat.card_congr e.toEquiv, Nat.card_perm, Nat.card_fin]
      decide
  have hmul := K.card_mul_index
  rw [K.index_eq_card, hG] at hmul
  have hKcard : Nat.card K = 8 ∨ Nat.card K = 4 := by
    rcases hQcard with h | h <;> rw [h] at hmul <;> omega
  have hKpg := P.isPGroup'.to_le P.normalCore_le
  have hKdiv : Nat.card K ∣ 8 := by
    rcases hKcard with h | h
    · rw [h]
    · rw [h]
      decide
  let Z := (center K).map K.subtype
  let eZ := (center K).equivMapOfInjective K.subtype K.subtype_injective
  have hZ : 2 ∣ Nat.card Z := by
    rw [← Nat.card_congr eZ.toEquiv]
    obtain ⟨k, hk, hcard⟩ : ∃ k > 0, Nat.card (center K) = 2 ^ k := by
      rcases hKcard with h | h
      · exact IsPGroup.card_center_eq_prime_pow (n := 3) h (by decide)
      · exact IsPGroup.card_center_eq_prime_pow (n := 2) h (by decide)
    exact hcard ▸ dvd_pow_self _ (ne_of_gt hk)
  exact exists_central_two_of_conjugation_range Z hZ
    (center_range_of_small_two_kernel K hKpg hKdiv hQ)

end Erdos1160

/-- info: 'Erdos1160.exists_central_two_of_nonsolvable_order_four_hundred_eighty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_central_two_of_nonsolvable_order_four_hundred_eighty
