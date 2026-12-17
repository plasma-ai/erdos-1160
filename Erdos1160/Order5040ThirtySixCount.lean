module

public import Erdos1160.Order5040ThirtySixMarks
import all Erdos1160.Order2520MoverGeneration

/-! # Counting the simple order 5040 groups with thirty-six Sylow sevens -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160.Order5040

local instance order5040CountPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance order5040CountPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance order5040CountPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

abbrev ThirtySixBranch (G : FiniteGrp.{0}) := IsSimpleGroup G ∧ Nat.card (Sylow 7 G) = 36
private abbrev Mark (v : Ambient) := {K : Subgroup (TwoMark v) // Nat.card K = 4}
private noncomputable def model (v : Ambient) (c : Mark v) :=
  (zpowers v ⊔ FiveMark v) ⊔ c.val.map (TwoMark v).subtype

private theorem normalized_marks (G : FiniteGrp.{0}) [IsSimpleGroup G] (hG : Nat.card G = 5040)
    (hs : Nat.card (Sylow 7 G) = 36) (P : Sylow 7 G) (v : Ambient)
    (hv : v.cycleType = Multiset.replicate 5 7) :
    ∃ (F : G →* Ambient) (c : Mark v), Function.Injective F ∧
      (normalizer (P : Set G)).map F = model v c := by
  classical
  let H := normalizer (P : Set G)
  have nh := H.card_mul_index
  rw [← P.card_eq_index_normalizer, hs, hG] at nh
  have hH : Nat.card H = 140 := by omega
  have ht := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 720) hG (by decide)).1
  have hp : Nat.card P = 7 := ht
  obtain ⟨f, hf, hpf⟩ := normalized_thirty_six hs P hp v hv
  let R : Sylow 5 H := default
  let U : Sylow 2 H := default
  let V := R.toSubgroup.map H.subtype
  let W := U.toSubgroup.map H.subtype
  have hVH : V ≤ H := map_subtype_le _
  have hWH : W ≤ H := map_subtype_le _
  obtain ⟨hR, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 28) hH (by decide)
  have hV : Nat.card V = 5 := (card_map_of_injective H.subtype_injective).trans hR
  have hW : Nat.card W = 4 := (card_map_of_injective H.subtype_injective).trans
    (sylow_card_index_of_card_eq_prime_pow_mul U (a := 2) (k := 35) hH (by decide)).1
  have test : ∀ r ∈ (28 : ℕ).divisors, r ≡ 1 [MOD 5] → r = 1 := by decide
  have hcnt := test _ (Nat.mem_divisors.mpr ⟨hi ▸ R.card_dvd_index, by decide⟩) (card_sylow_modEq_one 5 H)
  let : Subsingleton (Sylow 5 H) := Finite.card_le_one_iff_subsingleton.mp hcnt.le
  let : R.toSubgroup.Normal := R.normal_of_subsingleton
  have hHV : H ≤ normalizer (V : Set G) := by
    apply (normal_subgroupOf_iff_le_normalizer hVH).mp
    change ((R.toSubgroup.map H.subtype).comap H.subtype).Normal
    rw [comap_map_eq_self_of_injective H.subtype_injective]
    infer_instance
  have hHM : H.map f ≤ SevenMark v := by
    change H.map f ≤ normalizer (zpowers v : Set Ambient)
    rw [← hpf]; exact le_normalizer_map f
  obtain ⟨m, hm⟩ := normalize_in_ambient H (SevenMark v) f hHM R
  let F := (MulAut.conj (m : Ambient)).toMonoidHom.comp f
  have hf' : Function.Injective F := (MulAut.conj (m : Ambient)).injective.comp hf
  have hpf' : P.toSubgroup.map F = zpowers v := by
    rw [show P.toSubgroup.map F = (P.toSubgroup.map f).map _ from (map_map _ _ _).symm, hpf]
    exact mem_normalizer_iff_map_conj_eq.mp m.property
  have hVF : V.map F = FiveMark v := eq_of_le_of_card_ge hm (by
    rw [card_map_of_injective hf', hV]; exact (fixed_mark_sizes v hv).1)
  have hHB : H.map F ≤ BothMarks v := le_inf (by
    change H.map F ≤ normalizer (zpowers v : Set Ambient)
    rw [← hpf']; exact le_normalizer_map F) (by
    change H.map F ≤ normalizer (FiveMark v : Set Ambient)
    rw [← hVF]; exact (map_mono hHV).trans (le_normalizer_map F))
  obtain ⟨n, hWn⟩ := normalize_in_ambient H (BothMarks v) F hHB U
  let F' := (MulAut.conj (n : Ambient)).toMonoidHom.comp F
  have hf'' : Function.Injective F' := (MulAut.conj (n : Ambient)).injective.comp hf'
  have hpf'' : P.toSubgroup.map F' = zpowers v := by
    rw [show P.toSubgroup.map F' = (P.toSubgroup.map F).map _ from (map_map _ _ _).symm, hpf']
    exact mem_normalizer_iff_map_conj_eq.mp n.property.1
  have hVF' : V.map F' = FiveMark v := by
    rw [show V.map F' = (V.map F).map _ from (map_map _ _ _).symm, hVF]
    exact mem_normalizer_iff_map_conj_eq.mp n.property.2
  let J := (P.toSubgroup ⊔ V) ⊔ W
  have h7 : 7 ∣ Nat.card J := hp ▸ card_dvd_of_le (show P.toSubgroup ≤ J from le_sup_left.trans le_sup_left)
  have h5 : 5 ∣ Nat.card J := hV ▸ card_dvd_of_le (show V ≤ J from le_sup_right.trans le_sup_left)
  have h4 : 4 ∣ Nat.card J := hW ▸ card_dvd_of_le (show W ≤ J from le_sup_right)
  have h35 : 35 ∣ Nat.card J := (by decide : Nat.Coprime 7 5).mul_dvd_of_dvd_of_dvd h7 h5
  have h140 : 140 ∣ Nat.card J := (by decide : Nat.Coprime 35 4).mul_dvd_of_dvd_of_dvd h35 h4
  have hJ : J = H := eq_of_le_of_card_ge (sup_le (sup_le P.le_normalizer hVH) hWH)
    (hH ▸ Nat.le_of_dvd Nat.card_pos h140)
  let B := (W.map F').subgroupOf (TwoMark v)
  have hB : Nat.card B = 4 := (Nat.card_congr (subgroupOfEquivOfLe hWn).toEquiv).trans
    ((card_map_of_injective hf'').trans hW)
  refine ⟨F', ⟨B, hB⟩, hf'', ?_⟩
  change H.map F' = _
  rw [← hJ]; change ((P.toSubgroup ⊔ V) ⊔ W).map F' = (zpowers v ⊔ FiveMark v) ⊔ B.map _
  rw [Subgroup.map_sup, Subgroup.map_sup, hpf'', hVF', subgroupOf_map_subtype, inf_eq_left.mpr hWn]

theorem thirty_six_count :
    gWith ThirtySixBranch 5040 ≤ 64 * Order5616.involutionBudget 36 := by
  classical
  obtain ⟨v, hv⟩ := (Perm.exists_with_cycleType_iff (Fin 36) (m := Multiset.replicate 5 7)).mpr (by decide)
  let code (a : Mark v × Order5616.Involution 36) :=
    cls (FiniteGrp.of ↥(model v a.1 ⊔ zpowers a.2.val))
  have hcov : classesWith ThirtySixBranch 5040 ⊆ Set.range code := by
    rintro _ ⟨G, ⟨hG, hs, hc⟩, rfl⟩
    let : IsSimpleGroup G := hs
    let P : Sylow 7 G := default
    let H := normalizer (P : Set G)
    have hmax := seven_maximal_of_thirty_six hG hc P
    change IsCoatom H at hmax
    obtain ⟨F, c, hf, hm⟩ := normalized_marks G hG hc P v hv
    obtain ⟨i, hi⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hG]; decide)
    obtain ⟨u, hu, hout⟩ := Order2520.exists_involution_outside H hmax.1 i hi
    have hgen : H ⊔ zpowers u = ⊤ := hmax.2 _ (lt_of_le_of_ne le_sup_left fun h => hout (by
      rw [h]; exact (show zpowers u ≤ H ⊔ zpowers u from le_sup_right) (mem_zpowers u)))
    let t : Order5616.Involution 36 := ⟨F u, by rw [← map_pow, ← hu, pow_orderOf_eq_one, map_one]⟩
    have hr : F.range = model v c ⊔ zpowers t.val := by
      rw [← Subgroup.map_top, ← hgen, Subgroup.map_sup, hm, MonoidHom.map_zpowers]
    exact ⟨⟨c, t⟩, ((cls_eq_iff _ _).mpr ⟨(MonoidHom.ofInjective hf).trans (MulEquiv.subgroupCongr hr)⟩).symm⟩
  have hcard : Nat.card (Mark v × Order5616.Involution 36) ≤ 64 * Order5616.involutionBudget 36 := by
    rw [Nat.card_prod]; exact Nat.mul_le_mul (two_mark_count v hv) (Order5616.card_involution_le _)
  exact (Set.ncard_le_ncard hcov (Set.finite_range _)).trans
    ((Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective).trans hcard)

end Erdos1160.Order5040
