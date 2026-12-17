module

public import Erdos1160.PrimeTimesSmaller

import Erdos1160.ElevenCycleNormalizerTwelve
import Erdos1160.FourSylowThree
import all Erdos1160.OrderFiveHundredTwentyEightSylow
import Erdos1160.OrderTwoHundredSixtyFourCore
import Erdos1160.SylowCore

/-!
# Sylow eleven subgroups at order 1056

In the twelve-point action, the kernel has order four or eight. The
image of order 264 contains an odd permutation, so its sign kernel has
order 132. The image for the other kernel already has order 132.
-/

@[expose] public section

open CategoryTheory Equiv

namespace Erdos1160

private theorem has_normal_eleven_of_small_quotient_kernel {G H : FiniteGrp.{0}}
    (f : G →* H) (hf : Function.Surjective f) (hK : Nat.card f.ker < 11)
    (hH : HasNormalPrime 11 H) : HasNormalPrime 11 G := by
  obtain ⟨N, hNnormal, hN⟩ := hH
  let L := N.comap f
  let : L.Normal := hNnormal.comap f
  have hNindex := N.card_mul_index
  rw [hN] at hNindex
  have hLindex := L.card_mul_index
  rw [show L.index = N.index from N.index_comap_of_surjective hf] at hLindex
  have hquot := Subgroup.card_ker_mul_card_of_surjective hf
  have hprod : (11 * Nat.card f.ker) * N.index = Nat.card G := by
    rw [Nat.mul_comm 11, Nat.mul_assoc, hNindex, hquot]
  have hpos : 0 < N.index := by rw [N.index_eq_card]; exact Nat.card_pos
  have hL : Nat.card L = 11 * Nat.card f.ker :=
    Nat.eq_of_mul_eq_mul_right hpos (hLindex.trans hprod.symm)
  have hp : Nat.Prime 11 := by decide
  let : Fact (Nat.Prime 11) := ⟨hp⟩
  have hKpos : 0 < Nat.card f.ker := Nat.card_pos
  obtain ⟨P, hPnormal, hP⟩ := exists_normal_prime_of_card_mul_of_lt hp hKpos hK hL
  have hndvd : ¬ 11 ∣ Nat.card f.ker := fun h => (not_le_of_gt hK) (Nat.le_of_dvd hKpos h)
  let S : Sylow 11 L := Sylow.ofCard P (by
    rw [hP, hL, Nat.factorization_mul hp.ne_zero hKpos.ne', Finsupp.add_apply,
      hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero, pow_one])
  let : P.Characteristic := S.characteristic_of_normal hPnormal
  exact ⟨P.map L.subtype, inferInstance,
    (Subgroup.card_map_of_injective L.subtype_injective).trans hP⟩

/-- Every group of order 1056 has a normal subgroup of order eleven. -/
theorem has_normal_eleven_of_card_one_thousand_fifty_six (G : FiniteGrp.{0})
    (hG : Nat.card G = 1056) : HasNormalPrime 11 G := by
  classical
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 G := default
  have hP (Q : Sylow 11 G) : Nat.card Q = 11 ∧ Q.index = 96 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 96) hG (by decide)
  have hd : Nat.card (Sylow 11 G) ∣ 96 := (hP P).2 ▸ P.card_dvd_index
  have htest : ∀ d : Fin 97, (d : ℕ) ∣ 96 → (d : ℕ) ≡ 1 [MOD 11] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 12 := by decide +kernel
  have hc : Nat.card (Sylow 11 G) = 1 ∨ Nat.card (Sylow 11 G) = 12 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 11 G)
  rcases hc with hc | hc
  · let : Subsingleton (Sylow 11 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  let X := Sylow 11 G
  let : Fintype X := Fintype.ofFinite X
  have hX : Fintype.card X = 12 := Nat.card_eq_fintype_card.symm.trans hc
  let f := MulAction.toPermHom G X
  let N := Subgroup.normalizer (P : Set G)
  have hle : f.ker ≤ N := by
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun x : Perm X => x P) (MonoidHom.mem_ker.mp hg)
  have hN : Nat.card N = 88 := by
    have h := N.card_mul_index
    change Nat.card N * N.index = Nat.card G at h
    rw [show N.index = 12 from P.card_eq_index_normalizer.symm.trans hc, hG] at h
    omega
  have hkprime : ¬ 11 ∣ Nat.card f.ker :=
    not_dvd_card_sylow_action_ker_of_card_eq_prime (fun Q => (hP Q).1) (by rw [hc]; decide)
  let s := f.comp (P : Subgroup G).subtype
  have hsP : Nat.card s.ker ∣ 11 := by
    have h := s.ker.card_subgroup_dvd_card
    change Nat.card s.ker ∣ Nat.card P at h
    rwa [(hP P).1] at h
  have hsmap : s.ker.map (P : Subgroup G).subtype ≤ f.ker := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hsker : Nat.card s.ker = 1 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hsP with h | h
    · exact h
    · have hC := (Subgroup.card_map_of_injective (P : Subgroup G).subtype_injective :
          Nat.card (s.ker.map (P : Subgroup G).subtype) = Nat.card s.ker)
      exact (hkprime (hC.trans h ▸ Subgroup.card_dvd_of_le hsmap)).elim
  let C := (P : Subgroup G).map f
  have hC : Nat.card C = 11 := by
    have h := Subgroup.card_ker_mul_card_range s
    rw [hsker, one_mul, (hP P).1] at h
    rwa [show s.range = C by
      change (f.comp (P : Subgroup G).subtype).range = _
      rw [MonoidHom.range_comp, Subgroup.range_subtype]] at h
  let u := f.comp N.subtype
  have hu : u.range ≤ Subgroup.normalizer (C : Set (Perm X)) := by
    change (f.comp N.subtype).range ≤ _
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    exact Subgroup.le_normalizer_map f
  have hU : Nat.card u.range ∣ 110 := (Subgroup.card_dvd_of_le hu).trans
    (card_normalizer_eleven_perm_twelve_dvd hX C hC)
  have hcard : Nat.card u.ker = Nat.card f.ker :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  have huN := Subgroup.card_ker_mul_card_range u
  rw [hcard, hN] at huN
  have hk88 : Nat.card f.ker ∣ 88 := huN ▸ dvd_mul_right _ _
  have hkd : Nat.card f.ker ∣ 8 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr hkprime).symm.dvd_of_dvd_mul_left
      hk88
  have hkSmall : Nat.card f.ker < 11 :=
    (Nat.le_of_dvd (by decide : 0 < 8) hkd).trans_lt (by decide)
  have htest : ∀ k : Fin 9, (k : ℕ) ∣ 8 → (k : ℕ) = 1 ∨ (k : ℕ) = 2 ∨
      (k : ℕ) = 4 ∨ (k : ℕ) = 8 := by
    decide +kernel
  have hk : Nat.card f.ker = 1 ∨ Nat.card f.ker = 2 ∨ Nat.card f.ker = 4 ∨ Nat.card f.ker = 8 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hkd)⟩ hkd
  have hprod := Subgroup.card_ker_mul_card_range f
  rw [hG] at hprod
  rcases hk with hk | hk | hk | hk
  · rw [hk, one_mul] at huN
    exact ((by decide : ¬ 88 ∣ 110) (huN ▸ hU)).elim
  · have huCard : Nat.card u.range = 44 := by rw [hk] at huN; omega
    exact ((by decide : ¬ 44 ∣ 110) (huCard ▸ hU)).elim
  · have huCard : Nat.card u.range = 22 := by rw [hk] at huN; omega
    have hRange : Nat.card f.range = 264 := by rw [hk] at hprod; omega
    obtain ⟨b, hb⟩ := exists_odd_mem_order_twenty_two_eleven_normalizer hX C u.range hC huCard hu
    have hbRange : (b : Perm X) ∈ f.range := by
      obtain ⟨x, hx⟩ := b.property
      exact ⟨x, hx⟩
    have hnorm := has_normal_eleven_of_odd_permutation_group_order264 f.range hRange ⟨b, hbRange⟩ hb
    exact has_normal_eleven_of_small_quotient_kernel (H := FiniteGrp.of f.range)
      f.rangeRestrict f.rangeRestrict_surjective
      ((MonoidHom.ker_rangeRestrict f).symm ▸ hkSmall) hnorm
  · have hRange : Nat.card f.range = 132 := by rw [hk] at hprod; omega
    have hnorm := exists_normal_eleven_of_card_one_hundred_thirty_two (FiniteGrp.of f.range) hRange
    exact has_normal_eleven_of_small_quotient_kernel (H := FiniteGrp.of f.range)
      f.rangeRestrict f.rangeRestrict_surjective
      ((MonoidHom.ker_rangeRestrict f).symm ▸ hkSmall) hnorm

/--
info: 'Erdos1160.has_normal_eleven_of_card_one_thousand_fifty_six' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms has_normal_eleven_of_card_one_thousand_fifty_six

end Erdos1160
