module

public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.OddPartTwentySevenCore
import Erdos1160.OddPartTwentySevenResidualCount
public import Erdos1160.OddHallPreimageCentralizer
import Erdos1160.External.Burnside.Burnside
import Erdos1160.FrattiniSylowThree
import Erdos1160.DihedralBinaryKernelCount
import Erdos1160.SolvablePrimePowerCore

/-!
# A normal odd subgroup at odd part twenty-seven

The Sylow-three action on the binary core has nontrivial kernel when
the binary core has rank at most five. This kernel must meet the preimage of the
self-centralizing odd core of the quotient.
-/

@[expose] public section

open scoped commutatorElement

namespace Erdos1160

def HasNormalTernarySubgroup (G : FiniteGrp.{0}) : Prop :=
  ∃ L : Subgroup G, L.Normal ∧ (Nat.card L = 3 ∨ Nat.card L = 9 ∨ Nat.card L = 27)

/-- A low rank binary core forces a nontrivial normal ternary subgroup. -/
theorem normal_ternary_subgroup_of_binary_core_rank_le_five (G : FiniteGrp.{0})
    {a : ℕ} (hG : Nat.card G = 2 ^ a * 27) (P : Sylow 2 G)
    (hRk : Group.rank P.normalCore ≤ 5) : HasNormalTernarySubgroup G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Group.IsSolvable G := burnside_solvable (p := 2) (q := 3) (a := a) (b := 3) hG
  let K := P.normalCore
  let Q := G ⧸ K
  obtain ⟨_, _, hQ, V, r, hr, hR, hcentral⟩ :=
    exists_selfCentralizing_prime_core_of_solvable_sylow_two_core_quotient (p := 3)
      (a := a) (e := 3) P (by decide) hG
  let R := V.normalCore
  let H : Sylow 3 G := default
  have hH : Nat.card H = 27 :=
    (sylow_card_index_of_card_eq_prime_pow_mul H (a := 3) (k := 2 ^ a)
      (hG.trans (Nat.mul_comm _ _))
      (fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))).1
  let π := QuotientGroup.mk' K
  let q := π.comp ((H : Subgroup G).subtype)
  let U : Sylow 3 Q := H.mapSurjective (QuotientGroup.mk'_surjective K)
  have hUr : (U : Subgroup Q) = q.range := by
    simp only [U, Sylow.coe_mapSurjective, q, MonoidHom.range_comp, Subgroup.range_subtype, π]
  have hRU : R ≤ q.range := hUr ▸ (V.isPGroup'.to_le V.normalCore_le).le_sylow_of_normal U
  let R₀ := R.comap q
  let : R₀.Normal := Subgroup.normal_comap q
  have hHN : (H : Subgroup G) ≤ Subgroup.normalizer (K : Set G) := K.normalizer_eq_top ▸ le_top
  let θ := K.normalizerMonoidHom.comp (Subgroup.inclusion hHN)
  let N := θ.ker
  let : N.Normal := inferInstanceAs θ.ker.Normal
  let : Finite (MulAut K) := Finite.of_injective (fun e : MulAut K => (e : K → K)) DFunLike.coe_injective
  obtain ⟨A, hA⟩ := (H.isPGroup'.of_surjective θ.rangeRestrict θ.rangeRestrict_surjective).exists_le_sylow
  have hweights : ∀ d : Fin 6, 3 ^ (d.val / 2 + (d.val / 2).factorial.factorization 3) ≤ 9 := by
    decide +kernel
  have hAuto : Nat.card A ≤ 9 :=
    (Nat.le_of_dvd (by positivity) (card_sylow_three_mulAut_dvd_three_pow_frattini
      (P.isPGroup'.to_le P.normalCore_le) A)).trans
      (hweights ⟨Group.rank K, Nat.lt_succ_of_le hRk⟩)
  have hN : N ≠ ⊥ := by
    intro hbot
    have hθ := (MonoidHom.ker_eq_bot_iff θ).mp hbot
    have he := Nat.card_congr (MulEquiv.ofBijective θ.rangeRestrict
      ⟨MonoidHom.rangeRestrict_injective_iff.mpr hθ, θ.rangeRestrict_surjective⟩).toEquiv
    have hle := (Nat.card_le_card_of_injective (Subgroup.inclusion hA)
      (Subgroup.inclusion_injective hA)).trans hAuto
    rw [← he, hH] at hle
    omega
  let J := N ⊓ R₀
  have hJ : J ≠ ⊥ := by
    intro hbot
    have hcle : ⁅N, R₀⁆ ≤ J := Subgroup.commutator_le_inf N R₀
    have hcom : ⁅N, R₀⁆ = ⊥ := eq_bot_iff.mpr (hcle.trans hbot.le)
    have hNcentral := Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcom
    have hNR : N ≤ R₀ := by
      intro x hx
      apply hcentral
      rw [Subgroup.mem_centralizer_iff]
      intro y hy
      obtain ⟨z, hz⟩ := MonoidHom.mem_range.mp (hRU hy)
      have hzR : z ∈ R₀ := by change q z ∈ R; rw [hz]; exact hy
      simpa only [map_mul, hz] using congrArg q
        ((Subgroup.mem_centralizer_iff.mp (hNcentral hx)) z hzR)
    exact hN (by simpa only [J, inf_of_le_left hNR] using hbot)
  let W := R.comap π
  let : W.Normal := Subgroup.normal_comap π
  have hKW : K ≤ W := QuotientGroup.le_comap_mk' K R
  have hWindex : W.index = R.index := R.index_comap_of_surjective (QuotientGroup.mk'_surjective K)
  have hrel : K.relIndex W = 3 ^ r := by
    have h₁ := Subgroup.relIndex_mul_index hKW
    rw [hWindex, K.index_eq_card] at h₁
    have h₂ := R.card_mul_index
    rw [hR] at h₂
    have hi : 0 < R.index := by rw [R.index_eq_card]; exact Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_right hi (h₁.trans h₂.symm)
  have hJC : J.map (H : Subgroup G).subtype ≤ W ⊓ Subgroup.centralizer (K : Set G) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hx.2, ?_⟩
    have hθ : Subgroup.inclusion hHN x ∈ K.normalizerMonoidHom.ker :=
      MonoidHom.mem_ker.mpr (MonoidHom.mem_ker.mp hx.1)
    rwa [Subgroup.normalizerMonoidHom_ker] at hθ
  have hJsize : Nat.card J ∣ 3 ^ 3 := by
    have hd := J.card_subgroup_dvd_card
    rw [hH] at hd
    exact hd
  obtain ⟨j, hj, hjcard⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hJsize
  have hjpos : 0 < j := by
    by_contra! h
    rw [show j = 0 by omega, pow_zero] at hjcard
    exact hJ (J.eq_bot_of_card_eq hjcard)
  have hJdiv : 3 ∣ Nat.card (W ⊓ Subgroup.centralizer (K : Set G) : Subgroup G) := by
    have hjd : 3 ∣ Nat.card J := by
      rw [hjcard, ← Nat.sub_add_cancel (show 1 ≤ j from hjpos), pow_succ]
      exact dvd_mul_left _ _
    have hmap : Nat.card (J.map (H : Subgroup G).subtype) = Nat.card J :=
      Subgroup.card_map_of_injective (H : Subgroup G).subtype_injective
    exact (hmap.symm ▸ hjd).trans (Subgroup.card_dvd_of_le hJC)
  obtain ⟨L, hL, _, hLdiv, hLd⟩ :=
    exists_normal_odd_subgroup_of_dvd_card_preimage_centralizer K W hKW
      (P.isPGroup'.to_le P.normalCore_le) hrel (by decide : 3 ≠ 2) hJdiv
  obtain ⟨i, hi, hLcard⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hLd
  have hicase : i = 1 ∨ i = 2 ∨ i = 3 := by
    have hine : i ≠ 0 := by rintro rfl; rw [pow_zero] at hLcard; norm_num [hLcard] at hLdiv
    omega
  refine ⟨L, hL, ?_⟩
  rcases hicase with rfl | rfl | rfl <;> norm_num [hLcard]

/-- The mixed cases at order 6912 have quotient order 54 or 108, with normal Sylow three. -/
theorem order6912_core_cases (G : FiniteGrp.{0}) (hG : Nat.card G = 6912)
    (htwo : ¬ HasNormalSylowTwo G) (hodd : ¬ HasNormalTernarySubgroup G) :
    ∃ (P : Sylow 2 G) (b : ℕ), (b = 1 ∨ b = 2) ∧
      Nat.card P.normalCore = 2 ^ (8 - b) ∧ Nat.card (G ⧸ P.normalCore) = 2 ^ b * 27 ∧
      ∃ H : Subgroup (G ⧸ P.normalCore), H.Normal ∧ Nat.card H = 27 := by
  let P : Sylow 2 G := default
  obtain ⟨b, hb1, _, hK, hQ⟩ := odd_part_twenty_seven_core_data (a := 8) P hG
    (fun h => htwo ⟨P, h⟩)
  have hhigh : 6 ≤ Group.rank P.normalCore := by
    by_contra! hl
    exact hodd (normal_ternary_subgroup_of_binary_core_rank_le_five G (a := 8) hG P (by omega))
  have hr := rank_le_of_card_two_pow P.normalCore hK
  have hb : b = 1 ∨ b = 2 := by omega
  let S : Sylow 3 (G ⧸ P.normalCore) := default
  have hnormal : S.toSubgroup.Normal := by
    by_contra h
    let : Group.IsSolvable G := isSolvable_of_card_two_pow_mul_prime_cube (p := 3) (a := 8) hG
    have hcore (N : Subgroup (G ⧸ P.normalCore)) (hn : N.Normal) (hp : IsPGroup 2 N) : N = ⊥ := by
      let : N.Normal := hn
      exact normal_pgroup_eq_bot_sylowCore_quotient P N hp
    have he := (solvable_odd_twenty_seven_nonnormal_sylow_three_order_cases S hQ hcore h).1
    omega
  exact ⟨P, b, hb, hK, hQ, S, hnormal,
    (odd_part_twenty_seven_core_normal_sylow_selfCentralizing (a := 8) P hG hQ S hnormal).1⟩

end Erdos1160
