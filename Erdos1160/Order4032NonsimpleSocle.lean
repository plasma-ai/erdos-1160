module

public import Erdos1160.Order4032RadicalFreeSylow
public import Erdos1160.SimplePrimeGenerationRank
import Erdos1160.RadicalFreeProductSocleProfile
import Erdos1160.Order1344SimpleTypeCount
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.Order2016RadicalQuotient
import all Erdos1160.Order1680RadicalFree

/-!
# The nonsimple radical-free groups of order 4032
-/

@[expose] public section

open Finset Subgroup

namespace Erdos1160

private theorem order4032_nonsimple_socle (G : FiniteGrp.{0}) (hG : Nat.card G = 4032)
    (hR : ∀ H : Subgroup G, H.Normal → Group.IsSolvable H → H = ⊥) (hn : ¬ IsSimpleGroup G) :
    ∃ S : FiniteGrp.{0}, Nat.card S = 1344 ∧ (IsSimpleGroup S ∧ ¬ IsMulCommutative S) ∧
      Nonempty (socle G ≃* S) := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  obtain ⟨k, s, hz, _, _, hprod, F, hF, _, ⟨e⟩⟩ := exists_nonabelian_simple_socle_profile G hR
  have h7 (i : Fin k) : 7 ∣ s i := by
    obtain ⟨hc, hi, hnc⟩ := hF i
    let : IsSimpleGroup (F i) := hi
    have hd : s i ∣ 4032 := (dvd_prod_of_mem s (mem_univ i)).trans (hG ▸ hprod)
    have ht : ∀ d ∈ (4032 : ℕ).divisors, ¬ 7 ∣ d → d.primeFactors.card ≤ 2 := by decide +kernel
    by_contra h
    have hs := isSolvable_of_primeFactors_card_le_two (F i)
      (hc.symm ▸ ht _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) h)
    exact hnc ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr hs⟩⟩
  have hp : 7 ^ k ∣ 4032 := by
    have h := prod_dvd_prod_of_dvd (s := univ) (fun _ : Fin k => 7) s (fun i _ => h7 i)
    simpa only [prod_const, card_univ, Fintype.card_fin, hG] using h.trans hprod
  have hk : k = 1 := by
    have hk0 : k ≠ 0 := fun he => (by rw [hG]; decide : Nat.card G ≠ 1) (hz.mp he)
    by_contra h
    exact (by decide : ¬ 7 ^ 2 ∣ 4032) ((pow_dvd_pow 7 (show 2 ≤ k by omega)).trans hp)
  subst k
  let S := socle G
  have es : S ≃* F 0 := e.trans (MulEquiv.piUnique _)
  let : IsSimpleGroup (F 0) := (hF 0).2.1
  have he := Nat.card_congr es.toEquiv
  have h7S : 7 ∣ Nat.card S := he.symm ▸ (hF 0).1.symm ▸ h7 0
  have hnt : S ≠ ⊤ := by
    intro ht
    exact hn ((Subgroup.topEquiv.symm.trans ((MulEquiv.subgroupCongr ht.symm).trans es)).isSimpleGroup)
  have hlt : Nat.card S < 4032 := (card_lt_of_lt (lt_top_iff_ne_top.mpr hnt)).trans_eq (Subgroup.card_top.trans hG)
  have hd : Nat.card S ∣ 4032 := hG ▸ S.card_subgroup_dvd_card
  have hns : ¬ Group.IsSolvable S := fun h => (hF 0).2.2 ⟨⟨IsSimpleGroup.comm_iff_isSolvable.mpr
    (by let : Group.IsSolvable S := h; exact Group.isSolvable_of_surjective (f := es.toMonoidHom) es.surjective)⟩⟩
  have hnot : ¬ 7 ∣ Nat.card (G ⧸ S) := by
    intro h
    have hm := S.card_mul_index
    rw [S.index_eq_card, hG] at hm
    exact (by decide : ¬ 7 * 7 ∣ 4032) (hm ▸ Nat.mul_dvd_mul h7S h)
  have hPS (P : Sylow 7 G) : P.toSubgroup ≤ S := by
    let f := QuotientGroup.mk' S
    let R := P.toSubgroup.map f
    have hP : Nat.card P = 7 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 576) hG (by decide)).1
    have h1 : Nat.card R = 1 := Nat.eq_one_of_dvd_coprimes (Nat.prime_seven.coprime_iff_not_dvd.mpr hnot)
      (hP ▸ P.toSubgroup.card_map_dvd f) R.card_subgroup_dvd_card
    have hle : P.toSubgroup ≤ f.ker := (Subgroup.map_eq_bot_iff (H := P.toSubgroup)).mp (R.eq_bot_of_card_eq h1)
    change P.toSubgroup ≤ (QuotientGroup.mk' S).ker at hle
    rwa [QuotientGroup.ker_mk'] at hle
  have hc : 64 ≤ Nat.card (Sylow 7 S) := (order4032_radical_free_sylow_seven_ge G hG hR).trans
    (Nat.card_le_card_of_injective (fun P : Sylow 7 G => P.subtype (hPS P)) (fun _ _ h => Sylow.subtype_injective h))
  have test : ∀ d ∈ (4032 : ℕ).divisors, d < 4032 → d ∣ 2016 ∨ d.primeFactors.card ≤ 2 ∨ d = 1344 := by decide +kernel
  have hS : Nat.card S = 1344 := by
    rcases test _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hlt with h | h | h
    · have hs := order2016_terminal_order_of_radical_free h hns
        (order1680_no_solvable_normal_subgroup (order1680_normal_solvableRadical_eq_bot hR S))
      let P : Sylow 7 S := default
      have hu (d : ℕ) (he : Nat.card S = d) (hm : d = 7 * (d / 7)) (hp : ¬ 7 ∣ d / 7)
          (ht : ∀ c ∈ (d / 7).divisors, c ≡ 1 [MOD 7] → c < 64) (hpos : d / 7 ≠ 0) : False := by
        obtain ⟨_, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := d / 7) (he.trans hm) hp
        exact (Nat.not_lt_of_ge hc) (ht _ (Nat.mem_divisors.mpr ⟨hi ▸ P.card_dvd_index, hpos⟩) (card_sylow_modEq_one 7 S))
      rcases hs with hh | hh | hh | hh <;> exact (hu _ hh (by decide) (by decide) (by decide +kernel) (by decide)).elim
    · exact (hns (isSolvable_of_primeFactors_card_le_two (FiniteGrp.of S) h)).elim
    · exact h
  exact ⟨F 0, he.symm.trans hS, (hF 0).2, ⟨es⟩⟩

/-- The nontrivial outer group needed over a fixed simple socle is cyclic of order three. -/
theorem gWith_order4032_radical_free_nonsimple_le :
    gWith (fun G => solvableRadical G = ⊥ ∧ ¬ IsSimpleGroup G) 4032 ≤ 361483781088 * 1344 ^ 2 := by
  classical
  let A (S : FiniteGrp.{0}) := IsSimpleGroup S ∧ ¬ IsMulCommutative S
  let C := classesWith A 1344
  let : Finite C := classesWith_finite A 1344
  let : Fintype C := Fintype.ofFinite C
  have hr (c : C) : ∃ S : FiniteGrp.{0}, (Nat.card S = 1344 ∧ A S) ∧ cls S = c.val := c.property
  let F (c : C) := (hr c).choose
  have hrow (c : C) : gWith (HasRadicalFreeSocleType (F c)) 4032 ≤ 1344 ^ 2 := by
    obtain ⟨⟨hc, hs, hna⟩, _⟩ := (hr c).choose_spec
    let : IsSimpleGroup (F c) := hs
    have hz : center (F c) = ⊥ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_right
      (fun h => hna (center_eq_top_iff.mp h))
    have hh := prime_pow_rank_le_card_of_simple (G := F c) Nat.prime_seven (hc.symm ▸ (by decide : 7 ∣ 1344))
    have h3 : Group.rank (F c) ≤ 3 := by
      by_contra! h
      have hb := (Nat.pow_le_pow_right (by decide : 0 < 7) (show 4 ≤ Group.rank (F c) by omega)).trans hh
      rw [hc] at hb
      exact (by decide : ¬ 7 ^ 4 ≤ 1344) hb
    have h := gWith_radical_free_of_socle_le_outer_prime_factor_tuples (F c) 4032
    have hlen : (4032 / 1344 : ℕ).primeFactorsList.length = 1 := by
      change (3 : ℕ).primeFactorsList.length = 1
      rw [Nat.primeFactorsList_prime Nat.prime_three]
      rfl
    rw [hc, hlen, pow_one] at h
    exact h.trans (hc ▸ card_outer_le_sq_of_center_eq_bot_of_rank_le_three hz h3)
  have hcover : gWith (fun G => solvableRadical G = ⊥ ∧ ¬ IsSimpleGroup G) 4032 ≤
      ∑ c : C, gWith (HasRadicalFreeSocleType (F c)) 4032 := by
    apply Higman.gWith_le_sum_of_order_cover
    rintro G hG ⟨hb, hn⟩
    have hR := order1680_no_solvable_normal_subgroup hb
    obtain ⟨S, hS, hA, ⟨e⟩⟩ := order4032_nonsimple_socle G hG hR hn
    let c : C := ⟨cls S, S, ⟨hS, hA⟩, rfl⟩
    obtain ⟨u⟩ := (cls_eq_iff S (F c)).mp (hr c).choose_spec.2.symm
    exact ⟨c, hR, ⟨e.trans u⟩⟩
  have hc : Nat.card C ≤ 361483781088 := gWith_order1344_nonabelian_simple_le
  calc
    _ ≤ _ := hcover
    _ ≤ ∑ _ : C, 1344 ^ 2 := sum_le_sum fun c _ => hrow c
    _ = Nat.card C * 1344 ^ 2 := by
      simp only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_eq_nat_card, Nat.cast_id]
    _ ≤ _ := Nat.mul_le_mul_right _ hc

end Erdos1160
