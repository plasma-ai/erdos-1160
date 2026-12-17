module

public import Erdos1160.Classes
import all Erdos1160.SmallProperSylowFiveSquare
import all Erdos1160.MarkedMoverCount
import Erdos1160.SylowCosetSimpleCensus

/-!
# The degree-seventeen simple groups of order 4080
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1160

private theorem order4080_generated_over_seventeen {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hG : Nat.card G = 4080) (P : Sylow 17 G) :
    ∃ t : G, Subgroup.closure ((P : Set G) ∪ {t}) = ⊤ := by
  classical
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hP : Nat.card P = 17 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 240) hG (by decide)).1
  let N := Subgroup.normalizer (P : Set G)
  have hN : N ≠ ⊤ := by
    intro ht
    let : P.toSubgroup.Normal := Subgroup.normalizer_eq_top_iff.mp ht
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with hb | hb
    · rw [hb, Subgroup.card_bot] at hP
      contradiction
    · rw [hb, Subgroup.card_top, hG] at hP
      contradiction
  obtain ⟨t, ht⟩ : ∃ t : G, t ∉ N := by
    by_contra! h
    exact hN ((Subgroup.eq_top_iff' N).mpr h)
  refine ⟨t, ?_⟩
  let H := Subgroup.closure ((P : Set G) ∪ {t})
  by_contra hh
  have hsmall : Nat.card H < 241 := card_lt_of_factorial_index_bound (k := 16)
    (by rw [hG]; decide) (by rw [hG]; decide) H hh
  have hle : P.toSubgroup ≤ H := fun _ hx => Subgroup.subset_closure (Or.inl hx)
  let R := P.subtype hle
  have hR : Nat.card R = 17 := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv).trans hP
  have hr := R.card_mul_index
  rw [hR] at hr
  have hpos : 0 < R.index := Nat.pos_of_ne_zero R.toSubgroup.index_ne_zero_of_finite
  have hupper := Nat.le_of_dvd hpos R.card_dvd_index
  have hmod := card_sylow_modEq_one 17 H
  change Nat.card (Sylow 17 H) % 17 = 1 at hmod
  let : Subsingleton (Sylow 17 H) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  let : R.toSubgroup.Normal := R.normal_of_subsingleton
  have hn : N.subgroupOf H = ⊤ :=
    (Subgroup.subgroupOf_normalizer_eq hle).trans R.toSubgroup.normalizer_eq_top
  have hth : t ∈ H := Subgroup.subset_closure (Or.inr (Set.mem_singleton t))
  exact ht (show (⟨t, hth⟩ : H) ∈ N.subgroupOf H from hn ▸ Subgroup.mem_top _)

private theorem order4080_embeds_of_index_seventeen {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (H : Subgroup G) (hi : H.index = 17) :
    ∃ f : G →* Perm (Fin 17), Function.Injective f := by
  have hproper : H ≠ ⊤ := by
    intro ht
    rw [ht, Subgroup.index_top] at hi
    contradiction
  have hc := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right fun h =>
    hproper (top_le_iff.mp (h ▸ H.normalCore_le))
  let e := (Finite.equivFin (G ⧸ H)).trans (finCongr (H.index_eq_card.symm.trans hi))
  let f := MulAction.toPermHom G (G ⧸ H)
  have hf : Function.Injective f :=
    (MonoidHom.ker_eq_bot_iff f).mp (H.normalCore_eq_ker.symm.trans hc)
  exact ⟨e.permCongrHom.toMonoidHom.comp f, e.permCongrHom.injective.comp hf⟩

/-- Fix one ambient Sylow seventeen subgroup. One coset then codes the remaining generator. -/
theorem gWith_order4080_simple_index_seventeen_le :
    gWith (fun G => IsSimpleGroup G ∧ ∃ H : Subgroup G, H.index = 17) 4080 ≤ 20922789888000 := by
  classical
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let A := Perm (Fin 17)
  let P₀ : Sylow 17 A := default
  let J := P₀.toSubgroup
  let rep (q : A ⧸ J) : A := (QuotientGroup.mk_surjective q).choose
  have hrep (q : A ⧸ J) : (rep q : A ⧸ J) = q := (QuotientGroup.mk_surjective q).choose_spec
  let model (q : A ⧸ J) := cls (FiniteGrp.of (Subgroup.closure ((J : Set A) ∪ {rep q})))
  have hA : Nat.card A = Nat.factorial 17 := by rw [Nat.card_perm, Nat.card_fin]
  have hJ : Nat.card J = 17 := by
    change Nat.card P₀ = 17
    rw [P₀.card_eq_multiplicity, hA]
    decide +kernel
  have hcover : classesWith (fun G => IsSimpleGroup G ∧ ∃ H : Subgroup G, H.index = 17) 4080 ⊆
      Set.range model := by
    rintro _ ⟨G, ⟨hG, hs, H, hi⟩, rfl⟩
    let : IsSimpleGroup G := hs
    obtain ⟨f, hf⟩ := order4080_embeds_of_index_seventeen H hi
    let P : Sylow 17 G := default
    have hP : Nat.card P = 17 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 240) hG (by decide)).1
    let R : Sylow 17 A := Sylow.ofCard (P.toSubgroup.map f) (by
      rw [Subgroup.card_map_of_injective hf, hP, hA]
      decide +kernel)
    obtain ⟨u, hu⟩ := exists_smul_eq A R P₀
    let c := (MulAut.conj u).toMonoidHom
    let f' := c.comp f
    have hf' : Function.Injective f' := (MulAut.conj u).injective.comp hf
    have hmap : P.toSubgroup.map f' = J := by
      rw [← Subgroup.map_map]
      exact congrArg Sylow.toSubgroup hu
    obtain ⟨t, ht⟩ := order4080_generated_over_seventeen hG P
    have hrange : f'.range = Subgroup.closure ((J : Set A) ∪ {f' t}) := by
      rw [← Subgroup.map_top, ← ht, MonoidHom.map_closure, Set.image_union, Set.image_singleton]
      change Subgroup.closure ((P.toSubgroup.map f' : Set A) ∪ {f' t}) = _
      rw [hmap]
    let q : A ⧸ J := f' t
    have hm := closure_eq_of_same_coset J (hrep q)
    exact ⟨q, ((cls_eq_iff G _).mpr
      ⟨(MonoidHom.ofInjective hf').trans (MulEquiv.subgroupCongr (hrange.trans hm.symm))⟩).symm⟩
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hcover (Set.finite_range model)
    _ ≤ Nat.card (A ⧸ J) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 20922789888000 := by rw [← J.index_eq_card, J.index_eq_card_div, hA, hJ]; decide

end Erdos1160
