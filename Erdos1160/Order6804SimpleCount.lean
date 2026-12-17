module

public import Erdos1160.OrderTwoHundredFiftyTwo
public import Erdos1160.Order4960And6072SimpleCount
import all Erdos1160.Order4960And6072SimpleCount
import all Erdos1160.Order3960RadicalQuotients
import all Erdos1160.Order1040SimpleSylow
import all Erdos1160.SmallProperSylowFiveSquare
import all Erdos1160.Order1260SimpleDivisors

public section

open Equiv Subgroup

namespace Erdos1160

private theorem order6804_seven_mover_generates {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    [Fact (Nat.Prime 7)] (hg : Nat.card G = 6804) (P : Sylow 7 G) (hP : Nat.card P = 7)
    (t : G) (ht : t ∉ normalizer (P : Set G)) : P.toSubgroup ⊔ zpowers t = ⊤ := by
  let H := P.toSubgroup ⊔ zpowers t
  by_contra hne
  have hPH : P.toSubgroup ≤ H := le_sup_left
  let R := P.subtype hPH
  have hR : Nat.card R = 7 := (Nat.card_congr (subgroupOfEquivOfLe hPH).toEquiv).trans hP
  have hi := R.card_mul_index
  rw [hR] at hi
  have hdiv : R.index ∣ 972 := by
    refine ⟨H.index, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 7) ?_⟩
    rw [← Nat.mul_assoc, hi, H.card_mul_index, hg]
  have hsmall := card_lt_of_factorial_index_bound (k := 9) (b := 681)
    (by rw [hg]; decide) (by rw [hg]; decide) H hne
  have htest : ∀ r ∈ Nat.divisors 972, 7 * r < 681 → ∀ d ∈ r.divisors,
      d ≡ 1 [MOD 7] → d = 1 ∨ 7 * r = 252 := by decide +kernel
  have hh := htest _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) (hi.symm ▸ hsmall) _
    (Nat.mem_divisors.mpr ⟨R.card_dvd_index, R.index_ne_zero_of_finite⟩) (card_sylow_modEq_one 7 H)
  have hnormal : R.toSubgroup.Normal := by
    rcases hh with h | h
    · let : Subsingleton (Sylow 7 H) := Finite.card_le_one_iff_subsingleton.mp h.le
      exact R.normal_of_subsingleton
    · have hcard := hi.symm.trans h
      obtain ⟨U, hU, hu⟩ := exists_normal_seven_of_card_two_hundred_fifty_two hcard
      let Q : Sylow 7 H := Sylow.ofCard U (by rw [hu, hcard]; decide +kernel)
      let : Unique (Sylow 7 H) := Q.unique_of_normal hU
      exact R.normal_of_subsingleton
  have htop : (normalizer (P : Set G)).subgroupOf H = ⊤ :=
    (subgroupOf_normalizer_eq hPH).trans R.toSubgroup.normalizer_eq_top
  have htm : t ∈ H := (show zpowers t ≤ H from le_sup_right) (mem_zpowers _)
  exact ht (show (⟨t, htm⟩ : H) ∈ (normalizer (P : Set G)).subgroupOf H from htop ▸ mem_top _)

theorem gWith_order6804_simple_le : gWith (fun G => IsSimpleGroup G) 6804 ≤ 213458046676875 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨c, hc⟩ : ∃ c : Perm (Fin 28), c.cycleType = Multiset.replicate 4 7 :=
    (Perm.exists_with_cycleType_iff (Fin 28)).mpr (by decide)
  have h := simple_count_le_fixed_free_involution_type (k := 14) (n := 6804) (by decide) c (by
    intro G hg hs
    let P : Sylow 7 G := default
    have hP : Nat.card P = 7 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 972) hg (by decide)).1
    have hN : normalizer (P : Set G) ≠ ⊤ := by
      intro he
      let : P.toSubgroup.Normal := normalizer_eq_top_iff.mp he
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with h | h
      · rw [h, card_bot] at hP; omega
      · rw [h, card_top, hg] at hP; omega
    obtain ⟨v, hv⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hg.symm ▸ (by decide : 2 ∣ 6804))
    have hex : ∃ t : G, orderOf t = 2 ∧ t ∉ normalizer (P : Set G) := by
      by_contra! hm
      let M := normalizer (P : Set G)
      have hbot : M.normalCore = ⊥ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal _).resolve_right
        (fun he => hN (top_le_iff.mp (he ▸ M.normalCore_le)))
      have hvcore : v ∈ M.normalCore := fun g => hm _ (by
        change orderOf (MulAut.conj g v) = 2
        exact (orderOf_injective (MulAut.conj g).toMonoidHom (MulAut.conj g).injective v).trans hv)
      rw [hbot, mem_bot] at hvcore
      rw [hvcore, orderOf_one] at hv
      omega
    obtain ⟨t, ht, htP⟩ := hex
    have hgen := order6804_seven_mover_generates hg P hP t htP
    let L : Sylow 3 G := default
    have hL (Q : Sylow 3 G) := sylow_card_index_of_card_eq_prime_pow_mul Q (a := 5) (k := 28) hg (by decide)
    have hproper : normalizer (L : Set G) ≠ ⊤ := by
      intro he
      let : L.toSubgroup.Normal := normalizer_eq_top_iff.mp he
      have hq := (hL L).1
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal L.toSubgroup with h | h
      · rw [h, card_bot] at hq; norm_num at hq
      · rw [h, card_top, hg] at hq; norm_num at hq
    have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal (normalizer (L : Set G)).normalCore).resolve_right
      (fun he => hproper (top_le_iff.mp (he ▸ (normalizer (L : Set G)).normalCore_le)))
    have hfac := (normalizer (L : Set G)).index_normalCore_dvd_factorial_index
    rw [hcore, index_bot, hg, ← L.card_eq_index_normalizer] at hfac
    have htest : ∀ d ∈ Nat.divisors 28, d ≡ 1 [MOD 3] → d ≤ 7 ∨ d = 28 := by
      decide +kernel
    have hd : Nat.card (Sylow 3 G) ∣ 28 := (hL L).2 ▸ L.card_dvd_index
    have htiny (d : ℕ) (hd' : d ≤ 7) : ¬6804 ∣ d.factorial :=
      fun h => (by decide : ¬6804 ∣ Nat.factorial 7) (h.trans (Nat.factorial_dvd_factorial hd'))
    have hcount := (htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 3 G)).resolve_left
      (fun h => htiny _ h hfac)
    have hn (Q : Sylow 3 G) : Nat.card (normalizer (Q : Set G)) = 243 := by
      have hh := (normalizer (Q : Set G)).card_mul_index
      rw [← Q.card_eq_index_normalizer, hcount, hg] at hh
      omega
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hP])
    have hz' : orderOf (z : G) = 7 := (Subgroup.orderOf_coe z).trans hz
    have hzP : zpowers (z : G) = P.toSubgroup := eq_of_le_of_card_ge (zpowers_le.mpr z.property)
      (by rw [Nat.card_zpowers, hz', hP])
    let u := MulAction.toPermHom G (Sylow 3 G)
    have hu : Function.Injective u := injective_sylow_action_of_simple (by rw [hcount]; decide)
    let e : Sylow 3 G ≃ Fin 28 := (Finite.equivFin _).trans (finCongr hcount)
    let f := e.permCongrHom.toMonoidHom.comp u
    have hf : Function.Injective f := e.permCongrHom.injective.comp hu
    have devoid (w : G) (hw : ¬orderOf w ∣ 243) (e' : Sylow 3 G ≃ Fin 28) :
        ∀ i, e'.permCongr (u w) i ≠ i := by
      rintro i he
      obtain ⟨Q, rfl⟩ := e'.surjective i
      have hfix : w • Q = Q := e'.injective (by simpa [u] using he)
      exact hw (hn Q ▸ (normalizer (Q : Set G)).orderOf_dvd_natCard (Sylow.smul_eq_iff_mem_normalizer.mp hfix))
    have hfixed := devoid z (by rw [hz']; decide) e
    have hsup : (f z).support = Finset.univ := Finset.eq_univ_iff_forall.mpr fun i => Perm.mem_support.mpr (hfixed i)
    have horder := (orderOf_injective f hf (z : G)).trans hz'
    have hrep := Perm.cycleType_of_pow_prime_eq_one (horder ▸ pow_orderOf_eq_one (f z))
    have hsum := (f z).sum_cycleType
    rw [hsup, Finset.card_univ, Fintype.card_fin] at hsum
    conv_lhs at hsum => rw [hrep, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id]
    have htype := hrep.trans (congrArg (Multiset.replicate · 7) (show (f z).cycleType.card = 4 by omega))
    obtain ⟨a, ha⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr (htype.trans hc.symm))
    let F := (e.trans a).permCongrHom.toMonoidHom.comp u
    have hF : Function.Injective F := (e.trans a).permCongrHom.injective.comp hu
    have hzF : F z = c := ha
    refine ⟨F t, by rw [← map_pow, ← ht, pow_orderOf_eq_one, map_one], devoid t (by rw [ht]; decide) _, ?_⟩
    have himg : F.range = zpowers c ⊔ zpowers (F t) := by
      rw [← Subgroup.map_top, ← hgen, ← hzP, Subgroup.map_sup, MonoidHom.map_zpowers, MonoidHom.map_zpowers, hzF]
    exact ⟨(MonoidHom.ofInjective hF).trans (MulEquiv.subgroupCongr himg)⟩)
  refine h.trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Perm.card_of_cycleType, Fintype.card_fin]
  decide +kernel

end Erdos1160

/-- info: 'Erdos1160.gWith_order6804_simple_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order6804_simple_le
