module

public import Erdos1160.Order1716ElementCounts
import all Erdos1160.Order1716ElementCounts
public import Erdos1160.OrderFourAutomorphismInvolutions
import Mathlib.GroupTheory.GroupAction.FixedPoints

@[expose] public section

open MulAction Subgroup

namespace Erdos1160.SeedFifteen

variable {G : Type} [Group G] [Finite G]

private theorem no_thirteen_involution (hG : Nat.card G = 29120)
    (h13 : ∀ P : Sylow 13 G, Nat.card (centralizer (P : Set G)) = 13)
    {z : G} (hz : orderOf z = 2) : ¬ 13 ∣ Nat.card (centralizer ({z} : Set G)) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  apply Erdos1160.prime_not_dvd_involution_centralizer (by decide) _ h13 hz
  intro P
  exact (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 2240) hG (by decide)).1

/-- A subgroup of order four normalized by a proper overgroup of an
order-448 subgroup supplies an involution with centralizer of index 13. -/
theorem large_four_normalizer_involution (hG : Nat.card G = 29120)
    (h13 : ∀ P : Sylow 13 G, Nat.card (centralizer (P : Set G)) = 13)
    (U H : Subgroup G) (hU : Nat.card U = 4) (hH : Nat.card H = 448)
    (hlt : H < normalizer (U : Set G)) :
    ∃ z : G, orderOf z = 2 ∧ Nat.card (centralizer ({z} : Set G)) = 2240 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨by decide⟩
  let N := normalizer (U : Set G)
  let f := U.normalizerMonoidHom
  let A := f.range
  let : Finite (MulAut U) :=
    Finite.of_injective (fun a : MulAut U => (a : U → U)) DFunLike.coe_injective
  have hA6 : Nat.card A ∣ 6 := A.card_subgroup_dvd_card.trans (card_mulAut_order_four_dvd_six hU)
  have hk := card_ker_mul_card_range f
  change Nat.card f.ker * Nat.card A = Nat.card N at hk
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := U) 2 (by rw [hU]; decide)
  have htG : orderOf (t : G) = 2 := (orderOf_coe t).trans ht
  have hNt : ¬ 13 ∣ Nat.card N := by
    intro hd
    have hk13 : 13 ∣ Nat.card f.ker := by
      rw [← hk] at hd
      exact ((show Nat.Prime 13 by decide).dvd_mul.mp hd).resolve_right
        (fun h => (by decide : ¬13 ∣ 6) (h.trans hA6))
    have he : Nat.card f.ker = Nat.card (centralizer (U : Set G)) := by
      dsimp only [f]
      rw [normalizerMonoidHom_ker]
      exact Nat.card_congr (subgroupOfEquivOfLe (centralizer_le_normalizer (U : Set G))).toEquiv
    have hle : centralizer (U : Set G) ≤ centralizer ({(t : G)} : Set G) :=
      centralizer_le (Set.singleton_subset_iff.mpr t.property)
    exact no_thirteen_involution hG h13 htG ((he ▸ hk13).trans (card_dvd_of_le hle))
  have hhN : 448 ∣ Nat.card N := hH ▸ card_dvd_of_le hlt.le
  have hgt : 448 < Nat.card N := hH ▸ card_lt_of_lt hlt
  have hdN : Nat.card N ∣ 29120 := hG ▸ N.card_subgroup_dvd_card
  obtain ⟨k,hkN⟩ := hhN
  have hk65 : k ∣ 65 := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 448)
    simpa only [← hkN] using hdN
  have htest : ∀ k ∈ (65 : ℕ).divisors, 448 < 448*k → ¬ 13 ∣ 448*k → 448*k = 2240 := by decide
  have hN : Nat.card N = 2240 := hkN.trans (htest k (Nat.mem_divisors.mpr ⟨hk65,by decide⟩)
    (hkN ▸ hgt) (hkN ▸ hNt))
  have hAd : Nat.card A ∣ 2240 := by
    rw [← hN, ← hk]
    exact dvd_mul_left _ _
  have hAp : IsPGroup 2 A := by
    have hA2 : Nat.card A ∣ 2 := Nat.dvd_gcd hA6 hAd
    rcases (Nat.dvd_prime Nat.prime_two).mp hA2 with h | h
    · exact IsPGroup.of_card (n := 0) h
    · exact IsPGroup.of_card (n := 1) h
  let F := FixedPoints.subgroup A U
  have hm := hAp.card_modEq_card_fixedPoints U
  change Nat.card U ≡ Nat.card F [MOD 2] at hm
  have hFe : 2 ∣ Nat.card F := Nat.modEq_zero_iff_dvd.mp (hm.symm.trans (by rw [hU]; decide))
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := F) 2 hFe
  let w : G := (z : U)
  have hw : orderOf w = 2 := (orderOf_coe (z : U)).trans ((orderOf_coe z).trans hz)
  let C := centralizer ({w} : Set G)
  have hNC : N ≤ C := by
    intro n hn
    let b : N := ⟨n,hn⟩
    have he := z.property (⟨f b, ⟨b,rfl⟩⟩ : A)
    have hh := congrArg (fun y : U => (y : G)) he
    change n * w * n⁻¹ = w at hh
    exact mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp hh)
  have hCd : 2240 ∣ Nat.card C := hN ▸ card_dvd_of_le hNC
  have hCG : Nat.card C ∣ 29120 := hG ▸ C.card_subgroup_dvd_card
  obtain ⟨j,hj⟩ := hCd
  have hj13 : j ∣ 13 := by
    apply Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2240)
    simpa only [← hj] using hCG
  rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp hj13 with hj1 | hj13
  · exact ⟨w,hw,by simpa only [hj1,Nat.mul_one] using hj⟩
  · exact (no_thirteen_involution hG h13 hw (by change 13 ∣ Nat.card C; rw [hj,hj13]; decide)).elim

end Erdos1160.SeedFifteen
