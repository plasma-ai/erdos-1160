module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Subgroup.Simple
import Erdos1160.SylowCore
import Mathlib.GroupTheory.Perm.Centralizer

/-!
# The order-504 family with a faithful action on nine points

A Sylow seven normalizer of order fourteen and any element outside it generate
the whole group. In the nine-point action, one permutation in the ambient
normalizer and one coset determine the group after fixing a Sylow seven subgroup.
-/

@[expose] public section

open Equiv

namespace Erdos1160

private abbrev Ambient := Perm (Fin 9)

/-- The order-504 counting predicate for thirty-six Sylow seven subgroups and
an embedding into the symmetric group on nine points. -/
def HasThirtySixSylowSevenDegreeNine (G : FiniteGrp.{0}) : Prop :=
  Nat.card (Sylow 7 G) = 36 ∧ ∃ f : G →* Perm (Fin 9), Function.Injective f

private theorem card_ambient : Nat.card Ambient = 362880 := by
  rw [Nat.card_perm, Nat.card_fin]
  decide

private theorem card_sylow_seven_of_index_dvd_seventy_two {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 7)] (P : Sylow 7 G) (hindex : P.index ∣ 72) :
    Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 ∨
      Nat.card (Sylow 7 G) = 36 := by
  have hd := P.card_dvd_index.trans hindex
  have hb := Nat.le_of_dvd (by decide : 0 < 72) hd
  have hm := card_sylow_modEq_one 7 G
  change Nat.card (Sylow 7 G) % 7 = 1 at hm
  have hcheck : ∀ a : Fin 73, a.val ∣ 72 → a.val % 7 = 1 →
      a.val = 1 ∨ a.val = 8 ∨ a.val = 36 := by decide +kernel
  exact hcheck ⟨_, Nat.lt_succ_of_le hb⟩ hd hm

private theorem normalizer_card_of_sylow_seven_count {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 7)] (hG : Nat.card G = 504) (P : Sylow 7 G)
    (h7 : Nat.card (Sylow 7 G) = 36) : Nat.card (Subgroup.normalizer (P : Set G)) = 14 := by
  have h := (Subgroup.normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, h7, hG] at h
  omega

private theorem normalizer_generate {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 7)] (hG : Nat.card G = 504) (P : Sylow 7 G)
    (h7 : Nat.card (Sylow 7 G) = 36) (t : G)
    (ht : t ∉ Subgroup.normalizer (P : Set G)) :
    Subgroup.closure ((Subgroup.normalizer (P : Set G) : Set G) ∪ {t}) = ⊤ := by
  let N := Subgroup.normalizer (P : Set G)
  let K := Subgroup.closure ((N : Set G) ∪ {t})
  have hNK : N ≤ K := fun x hx => Subgroup.subset_closure (Or.inl hx)
  have hPK : (P : Subgroup G) ≤ K := Subgroup.le_normalizer.trans hNK
  have htK : t ∈ K := Subgroup.subset_closure (Or.inr rfl)
  let Q := P.subtype hPK
  have hQ : Nat.card Q = 7 := by
    have hp := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 72) hG (by decide)).1
    rw [Sylow.coe_subtype, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPK).toEquiv]
    exact hp
  have hKdvd : Nat.card K ∣ 504 := hG ▸ K.card_subgroup_dvd_card
  have hprod : 7 * Q.index = Nat.card K := by
    simpa only [hQ] using Q.card_mul_index
  have hindex : Q.index ∣ 72 := by
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 7)).mp
    exact hprod ▸ hKdvd
  have hN := normalizer_card_of_sylow_seven_count hG P h7
  have hQN : Nat.card (Subgroup.normalizer (Q : Set K)) = 14 := by
    change Nat.card (Subgroup.normalizer (((P : Subgroup G).subgroupOf K) : Set K)) = 14
    rw [← Subgroup.subgroupOf_normalizer_eq hPK]
    exact (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hNK).toEquiv).trans hN
  have hK := (Subgroup.normalizer (Q : Set K)).card_mul_index
  rw [hQN, ← Q.card_eq_index_normalizer] at hK
  rcases card_sylow_seven_of_index_dvd_seventy_two Q hindex with h | h | h
  · let : Subsingleton (Sylow 7 K) := Finite.card_le_one_iff_subsingleton.mp h.le
    have hn : ((P : Subgroup G).subgroupOf K).Normal := Q.normal_of_subsingleton
    exact (ht ((Subgroup.normal_subgroupOf_iff_le_normalizer hPK).mp hn htK)).elim
  · rw [← hK, h] at hKdvd
    exact ((by decide : ¬ 112 ∣ 504) hKdvd).elim
  · rw [h] at hK
    exact K.eq_top_of_card_eq (hK.symm.trans hG.symm)

private theorem card_centralizer_seven_perm_nine (x : Ambient)
    (hx : orderOf x = 7) : Nat.card (Subgroup.centralizer ({x} : Set Ambient)) = 14 := by
  have hcycle := Perm.isCycle_of_prime_order' (σ := x) (hx.symm ▸ Nat.prime_seven) (by
    rw [hx, Fintype.card_fin]
    decide)
  have htype : x.cycleType = {7} := by
    rw [hcycle.cycleType, ← hcycle.orderOf, hx]
  rw [Perm.nat_card_centralizer, htype, Fintype.card_fin]
  decide

private theorem card_normalizer_seven_perm_nine_le (C : Subgroup Ambient)
    (hC : Nat.card C = 7) : Nat.card (Subgroup.normalizer (C : Set Ambient)) ≤ 84 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : IsCyclic C := isCyclic_of_prime_card hC
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := C) 7 (hC.symm ▸ dvd_rfl)
  have hx' : orderOf (x : Ambient) = 7 := (Subgroup.orderOf_coe x).trans hx
  let f := C.normalizerMonoidHom
  have hker : Nat.card f.ker ≤ 14 := by
    change Nat.card C.normalizerMonoidHom.ker ≤ 14
    rw [Subgroup.normalizerMonoidHom_ker, Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (C : Set Ambient))).toEquiv]
    exact (Subgroup.card_le_of_le (Subgroup.centralizer_le (Set.singleton_subset_iff.mpr x.property))).trans_eq
      (card_centralizer_seven_perm_nine (x : Ambient) hx')
  have hAut : Nat.card (MulAut C) = 6 := by
    rw [IsCyclic.card_mulAut, hC]
    decide
  have hrange : Nat.card f.range ≤ 6 :=
    (Subgroup.card_le_of_le (show f.range ≤ ⊤ from le_top)).trans_eq
      ((Subgroup.card_top (G := MulAut C)).trans hAut)
  rw [← Subgroup.card_ker_mul_card_range f]
  exact Nat.mul_le_mul hker hrange

private def chartNormalizer (C : Subgroup Ambient) (t : Ambient) : Subgroup Ambient :=
  Subgroup.closure ((C : Set Ambient) ∪ {t})

private abbrev ChartChoice (C : Subgroup Ambient) :=
  {t : Subgroup.normalizer (C : Set Ambient) // Nat.card (chartNormalizer C (t : Ambient)) = 14}

private theorem normalizer_chart_of_degree_nine [Fact (Nat.Prime 7)]
    (S : Sylow 7 Ambient) (G : FiniteGrp.{0}) (hG : Nat.card G = 504)
    (h : HasThirtySixSylowSevenDegreeNine G) :
    ∃ (t : ChartChoice S) (u : Ambient),
      Nonempty (G ≃* Subgroup.closure ((chartNormalizer S t.1.1 : Set Ambient) ∪ {u})) := by
  obtain ⟨h7, f, hf⟩ := h
  let P : Sylow 7 G := Classical.choice inferInstance
  let C := (P : Subgroup G).map f
  have hP := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 72) hG (by decide)
  have hC : Nat.card C = 7 := (Subgroup.card_map_of_injective hf).trans hP.1
  have hS : Nat.card S = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul S (a := 1) (k := 51840) card_ambient (by decide)).1
  let Q : Sylow 7 Ambient := Sylow.ofCard C (hC.trans (hS.symm.trans S.card_eq_multiplicity))
  obtain ⟨x, hx⟩ := MulAction.exists_smul_eq Ambient Q S
  let f' := (MulAut.conj x).toMonoidHom.comp f
  have hf' : Function.Injective f' := (MulAut.conj x).injective.comp hf
  have hIm : (P : Subgroup G).map f' = (S : Subgroup Ambient) := by
    change (P : Subgroup G).map ((MulAut.conj x).toMonoidHom.comp f) = (S : Subgroup Ambient)
    rw [← Subgroup.map_map]
    exact congrArg Sylow.toSubgroup hx
  let M := Subgroup.normalizer (P : Set G)
  let N := M.map f'
  have hM : Nat.card M = 14 := normalizer_card_of_sylow_seven_count hG P h7
  have hN : Nat.card N = 14 := (Subgroup.card_map_of_injective hf').trans hM
  have hle : N ≤ Subgroup.normalizer (S : Set Ambient) := by
    change N ≤ Subgroup.normalizer ((S : Subgroup Ambient) : Set Ambient)
    rw [← hIm]
    exact Subgroup.le_normalizer_map f'
  have hSN : (S : Subgroup Ambient) ≤ N := by
    rw [← hIm]
    exact Subgroup.map_mono Subgroup.le_normalizer
  have hNS : ¬ N ≤ (S : Subgroup Ambient) := by
    intro hle'
    have hc := Subgroup.card_le_of_le hle'
    omega
  obtain ⟨t, htN, htS⟩ : ∃ t : Ambient, t ∈ N ∧ t ∉ (S : Subgroup Ambient) := by
    by_contra! h
    exact hNS h
  let L := chartNormalizer S t
  have hSL : (S : Subgroup Ambient) ≤ L := fun y hy => Subgroup.subset_closure (Or.inl hy)
  have hLN : L ≤ N := by
    change Subgroup.closure ((S : Set Ambient) ∪ {t}) ≤ N
    rw [Subgroup.closure_le]
    exact Set.union_subset_iff.mpr ⟨hSN, Set.singleton_subset_iff.mpr htN⟩
  have htL : t ∈ L := Subgroup.subset_closure (Or.inr rfl)
  have hLgt : 7 < Nat.card L := hS ▸ Subgroup.card_lt_of_lt
    (lt_of_le_of_ne hSL (fun heq => htS (by rw [heq]; exact htL)))
  have hLdvd := Subgroup.card_dvd_of_le hLN
  rw [hN] at hLdvd
  have hLc : Nat.card L = 14 := by
    have hbound := Nat.le_of_dvd (by decide : 0 < 14) hLdvd
    interval_cases h : Nat.card L <;> norm_num [h] at *
  have hLN' : L = N := Subgroup.eq_of_le_of_card_ge hLN (hLc.trans hN.symm).ge
  have hMne : M ≠ ⊤ := by
    intro he
    have htop : Nat.card M = Nat.card G := he ▸ Subgroup.card_top
    omega
  obtain ⟨u, hu⟩ : ∃ u : G, u ∉ M := not_forall.mp (fun hall => hMne ((Subgroup.eq_top_iff' M).2 hall))
  have hgen := normalizer_generate hG P h7 u hu
  have hrange : Subgroup.closure ((N : Set Ambient) ∪ {f' u}) = f'.range := by
    rw [← Subgroup.map_top, ← hgen, MonoidHom.map_closure]
    simp only [Set.image_union, Set.image_singleton, Subgroup.coe_map, N, M]
  refine ⟨⟨⟨t, hle htN⟩, hLc⟩, f' u, ⟨(MonoidHom.ofInjective hf').trans ?_⟩⟩
  exact MulEquiv.subgroupCongr (hrange.symm.trans (congrArg
    (fun J : Subgroup Ambient => Subgroup.closure ((J : Set Ambient) ∪ {f' u})) hLN'.symm))

private theorem closure_eq_of_same_coset (N : Subgroup Ambient) {s t : Ambient}
    (h : (s : Ambient ⧸ N) = t) :
    Subgroup.closure ((N : Set Ambient) ∪ {s}) = Subgroup.closure ((N : Set Ambient) ∪ {t}) := by
  have hst : s⁻¹ * t ∈ N := QuotientGroup.eq.mp h
  have hts : t⁻¹ * s ∈ N := QuotientGroup.eq.mp h.symm
  have hmember (u v : Ambient) (huv : u⁻¹ * v ∈ N) :
      v ∈ Subgroup.closure ((N : Set Ambient) ∪ {u}) := by
    have hu := Subgroup.subset_closure (k := ((N : Set Ambient) ∪ {u})) (Or.inr (Set.mem_singleton u))
    have hw := Subgroup.subset_closure (k := ((N : Set Ambient) ∪ {u})) (Or.inl huv)
    simpa only [mul_inv_cancel_left] using Subgroup.mul_mem _ hu hw
  apply le_antisymm <;>
    rw [Subgroup.closure_le, Set.union_subset_iff, Set.singleton_subset_iff]
  · exact ⟨fun _ hx => Subgroup.subset_closure (Or.inl hx), hmember t s hts⟩
  · exact ⟨fun _ hx => Subgroup.subset_closure (Or.inl hx), hmember s t hst⟩

/-- Choosing a normalizer generator and a coset bounds the family admitting a
faithful action on nine points. -/
theorem order_five_hundred_four_degree_nine_classes_le :
    gWith HasThirtySixSylowSevenDegreeNine 504 ≤ 2177280 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let S : Sylow 7 Ambient := Classical.choice inferInstance
  have hS : Nat.card S = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul S (a := 1) (k := 51840) card_ambient (by decide)).1
  let I := ChartChoice S
  let A (t : I) := Ambient ⧸ chartNormalizer S t.1.1
  let rep {t : I} (q : A t) : Ambient := Classical.choose (QuotientGroup.mk_surjective q)
  have hrep {t : I} (q : A t) : (rep q : A t) = q := Classical.choose_spec (QuotientGroup.mk_surjective q)
  let model (c : Σ t : I, A t) := cls (FiniteGrp.of
    (Subgroup.closure ((chartNormalizer S c.1.1.1 : Set Ambient) ∪ {rep c.2})))
  have hcover : classesWith HasThirtySixSylowSevenDegreeNine 504 ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, hg⟩, rfl⟩
    obtain ⟨t, u, ⟨e⟩⟩ := normalizer_chart_of_degree_nine S G hG hg
    let q : A t := u
    have hmodels := closure_eq_of_same_coset (chartNormalizer S t.1.1) (hrep q)
    exact ⟨⟨t, q⟩, ((cls_eq_iff G _).mpr ⟨e.trans (MulEquiv.subgroupCongr hmodels.symm)⟩).symm⟩
  have hI : Nat.card I ≤ 84 :=
    (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
      (card_normalizer_seven_perm_nine_le S hS)
  have hA (t : I) : Nat.card (A t) = 25920 := by
    have hp := (chartNormalizer S t.1.1).card_mul_index
    rw [t.property, card_ambient, Subgroup.index_eq_card] at hp
    change 14 * Nat.card (A t) = 362880 at hp
    omega
  let : Fintype I := Fintype.ofFinite I
  calc
    gWith HasThirtySixSylowSevenDegreeNine 504 ≤ (Set.range model).ncard :=
      Set.ncard_le_ncard hcover (Set.finite_range model)
    _ ≤ Nat.card (Σ t : I, A t) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = ∑ t : I, Nat.card (A t) := Nat.card_sigma
    _ = 25920 * Nat.card I := by
      simp only [hA, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Nat.card_eq_fintype_card, Nat.mul_comm]
      rfl
    _ ≤ 2177280 := Nat.mul_le_mul_left _ hI

/-- A simple group with nine Sylow two subgroups acts faithfully on their
normalizer cosets. -/
theorem has_thirty_six_sylow_seven_degree_nine_of_simple (G : FiniteGrp.{0})
    [IsSimpleGroup G] (h2 : Nat.card (Sylow 2 G) = 9) (h7 : Nat.card (Sylow 7 G) = 36) :
    HasThirtySixSylowSevenDegreeNine G := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := Classical.choice inferInstance
  let H := Subgroup.normalizer (P : Set G)
  have hindex : H.index = 9 := P.card_eq_index_normalizer.symm.trans h2
  have hne : H ≠ ⊤ := by
    intro he
    rw [he, Subgroup.index_top] at hindex
    contradiction
  have hcore : H.normalCore = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right fun h =>
      hne (top_le_iff.mp (h ▸ H.normalCore_le))
  let e : G ⧸ H ≃ Fin 9 := (Finite.equivFin _).trans (finCongr (H.index_eq_card.symm.trans hindex))
  let f := MulAction.toPermHom G (G ⧸ H)
  have hf : Function.Injective f :=
    (MonoidHom.ker_eq_bot_iff f).mp (H.normalCore_eq_ker.symm.trans hcore)
  exact ⟨h7, e.permCongrHom.toMonoidHom.comp f, e.permCongrHom.injective.comp hf⟩

end Erdos1160

/-- info: 'Erdos1160.order_five_hundred_four_degree_nine_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_five_hundred_four_degree_nine_classes_le

/-- info: 'Erdos1160.has_thirty_six_sylow_seven_degree_nine_of_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.has_thirty_six_sylow_seven_degree_nine_of_simple
