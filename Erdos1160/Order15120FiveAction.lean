module

public import Erdos1160.Order15120SevenAction
import all Erdos1160.Order1980Simple
import Erdos1160.SylowMarkedTwoGenerators

@[expose] public section

open Subgroup Equiv

namespace Erdos1160.Order15120

theorem small_action_of_fifty_six_fives (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 15120) (hc : Nat.card (Sylow 5 G) = 56) :
    ∃ f : G →* Perm (Fin 36), Function.Injective f := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 5 G := default
  let N := normalizer (P : Set G)
  obtain ⟨hP, hi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 3024) hG (by decide)
  have hNi : N.index = 56 := P.card_eq_index_normalizer.symm.trans hc
  have hN : Nat.card N = 270 := by
    have h := N.card_mul_index.trans hG
    rw [hNi] at h
    omega
  let : IsCyclic P := isCyclic_of_prime_card hP
  let f := P.toSubgroup.normalizerMonoidHom
  have hAut : Nat.card (MulAut P) = 4 := by rw [IsCyclic.card_mulAut, hP]; decide
  have hd : Nat.card f.range ∣ 2 := Nat.dvd_gcd (hAut ▸ f.range.card_subgroup_dvd_card)
    (hN ▸ Subgroup.card_range_dvd f)
  have hr : Nat.card f.range = 2 := by
    refine ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left ?_
    intro h
    let : Subsingleton f.range := Finite.card_le_one_iff_subsingleton.mp h.le
    apply noncentral_sylow_normalizer_of_simple P (by rw [hP]; decide) (by rw [hi]; decide)
    intro a ha
    let x : N := ⟨a, ha⟩
    have hx : x ∈ f.ker := MonoidHom.mem_ker.mpr (congrArg Subtype.val (Subsingleton.elim (f.rangeRestrict x) 1))
    change x ∈ P.toSubgroup.normalizerMonoidHom.ker at hx
    rw [Subgroup.normalizerMonoidHom_ker] at hx
    exact hx
  let C := f.ker
  have hC : Nat.card C = 135 := by
    have h := card_ker_mul_card_range f
    change Nat.card C * Nat.card f.range = Nat.card N at h
    rw [hr, hN] at h
    omega
  let U : Sylow 3 C := default
  obtain ⟨hU, hiU⟩ := sylow_card_index_of_card_eq_prime_pow_mul U (a := 3) (k := 5) hC (by decide)
  have hn : Nat.card (Sylow 3 C) = 1 := by
    have hd : Nat.card (Sylow 3 C) ∣ 5 := by simpa only [hiU] using U.card_dvd_index
    rcases (Nat.dvd_prime Nat.prime_five).mp hd with h | h
    · exact h
    · have hm := card_sylow_modEq_one 3 C
      rw [h] at hm
      exact (by decide : ¬ 5 ≡ 1 [MOD 3]) hm |>.elim
  let : Subsingleton (Sylow 3 C) := Finite.card_le_one_iff_subsingleton.mp hn.le
  let : U.toSubgroup.Characteristic := Sylow.characteristic_of_normal U U.normal_of_subsingleton
  let R := U.toSubgroup.map C.subtype
  have hR : Nat.card R = 27 := (Subgroup.card_map_of_injective C.subtype_injective).trans hU
  let K := R.map N.subtype
  have hK : Nat.card K = 27 := (Subgroup.card_map_of_injective N.subtype_injective).trans hR
  let H := normalizer (K : Set G)
  have hNH : N ≤ H := by
    have h := R.le_normalizer_map N.subtype
    rw [R.normalizer_eq_top, ← MonoidHom.range_eq_map, N.range_subtype] at h
    exact h
  have hnp : H ≠ ⊤ := by
    intro he
    let : K.Normal := normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with h | h
    · rw [h, card_bot] at hK
      contradiction
    · rw [h, card_top, hG] at hK
      contradiction
  let Q := (IsPGroup.of_card (p := 3) (n := 3) hK).toSylow (by rw [index_eq_card_div, hG, hK]; decide)
  have hq : Nat.card (Sylow 3 G) = H.index := Q.card_eq_index_normalizer
  have hdH : H.index ∣ 56 := hNi ▸ index_dvd_of_le hNH
  have hle : H.index ≤ 36 := (by decide +kernel : ∀ i ∈ (56 : ℕ).divisors, i ≡ 1 [MOD 3] → i ≤ 36)
    _ (Nat.mem_divisors.mpr ⟨hdH, by decide⟩) (hq ▸ card_sylow_modEq_one 3 G)
  obtain ⟨j, hj⟩ := exists_embedding_of_simple_subgroup_index H hnp rfl
  exact exists_embedding_perm_of_le hle ⟨j, hj⟩

end Erdos1160.Order15120
