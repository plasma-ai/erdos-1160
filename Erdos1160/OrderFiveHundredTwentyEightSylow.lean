module

public import Erdos1160.OrderFiveHundredTwentyEightNormalElevenLift
import Erdos1160.ElevenCycleNormalizerTwelve
import Erdos1160.FourSylowThree
import Erdos1160.OrderTwoHundredSixtyFourCore
import Erdos1160.SylowCore

/-!
# Sylow eleven subgroups at order 528

In the twelve-point Sylow action, a kernel of order two gives a sign
kernel of order 132 in the image. A kernel of order four gives an image
of order 132 directly.
-/

@[expose] public section

open CategoryTheory Equiv

namespace Erdos1160

private theorem has_normal_eleven_of_odd_permutation_group_order264 {X : Type}
    [Fintype X] [DecidableEq X] (R : Subgroup (Perm X)) (hR : Nat.card R = 264)
    (b : R) (hb : Perm.sign (b : Perm X) = -1) : HasNormalPrime 11 (FiniteGrp.of R) := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let s := Perm.sign.comp R.subtype
  have hs : Function.Surjective s := by
    intro y
    rcases Int.units_eq_one_or y with h | h
    · exact ⟨1, (map_one s).trans h.symm⟩
    · exact ⟨b, hb.trans h.symm⟩
  have hprod := Subgroup.card_ker_mul_card_of_surjective hs
  rw [hR, Nat.card_eq_fintype_card (α := ℤˣ), Fintype.card_units_int] at hprod
  have hV : Nat.card s.ker = 132 := by omega
  have hNormal : ∃ Q : Subgroup s.ker, Q.Normal ∧ Nat.card Q = 11 :=
    exists_normal_eleven_of_card_one_hundred_thirty_two (FiniteGrp.of s.ker) hV
  obtain ⟨Q, hQ, hQcard⟩ := hNormal
  let T : Sylow 11 s.ker := Sylow.ofCard Q (by rw [hQcard, hV]; decide +kernel)
  let : Q.Characteristic := T.characteristic_of_normal hQ
  have hnormal : (Q.map s.ker.subtype).Normal := inferInstance
  exact ⟨Q.map s.ker.subtype, hnormal,
    (Subgroup.card_map_of_injective s.ker.subtype_injective).trans hQcard⟩

/-- Every group of order 528 has a normal subgroup of order eleven. -/
theorem has_normal_eleven_of_card_five_hundred_twenty_eight (G : FiniteGrp.{0})
    (hG : Nat.card G = 528) : HasNormalPrime 11 G := by
  classical
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 G := default
  have hP (Q : Sylow 11 G) : Nat.card Q = 11 ∧ Q.index = 48 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 48) hG (by decide)
  have hd : Nat.card (Sylow 11 G) ∣ 48 := (hP P).2 ▸ P.card_dvd_index
  have htest : ∀ d : Fin 49, (d : ℕ) ∣ 48 → (d : ℕ) ≡ 1 [MOD 11] →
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
  have hN : Nat.card N = 44 := by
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
  have hk44 : Nat.card f.ker ∣ 44 := huN ▸ dvd_mul_right _ _
  have hkd : Nat.card f.ker ∣ 4 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr hkprime).symm.dvd_of_dvd_mul_left
      hk44
  have htest : ∀ k : Fin 5, (k : ℕ) ∣ 4 → (k : ℕ) = 1 ∨ (k : ℕ) = 2 ∨ (k : ℕ) = 4 := by
    decide +kernel
  have hk : Nat.card f.ker = 1 ∨ Nat.card f.ker = 2 ∨ Nat.card f.ker = 4 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hkd)⟩ hkd
  have hprod := Subgroup.card_ker_mul_card_range f
  rw [hG] at hprod
  rcases hk with hk | hk | hk
  · rw [hk, one_mul] at huN
    exact ((by decide : ¬ 44 ∣ 110) (huN ▸ hU)).elim
  · have huCard : Nat.card u.range = 22 := by rw [hk] at huN; omega
    have hRange : Nat.card f.range = 264 := by rw [hk] at hprod; omega
    obtain ⟨b, hb⟩ := exists_odd_mem_order_twenty_two_eleven_normalizer hX C u.range hC huCard hu
    have hbRange : (b : Perm X) ∈ f.range := by
      obtain ⟨x, hx⟩ := b.property
      exact ⟨x, hx⟩
    have hnorm := has_normal_eleven_of_odd_permutation_group_order264 f.range hRange ⟨b, hbRange⟩ hb
    exact has_normal_eleven_of_order528_quotient (H := FiniteGrp.of f.range)
      f.rangeRestrict f.rangeRestrict_surjective hG
      (Or.inl ((MonoidHom.ker_rangeRestrict f).symm ▸ hk)) hnorm
  · have hRange : Nat.card f.range = 132 := by rw [hk] at hprod; omega
    have hnorm := exists_normal_eleven_of_card_one_hundred_thirty_two (FiniteGrp.of f.range) hRange
    exact has_normal_eleven_of_order528_quotient (H := FiniteGrp.of f.range)
      f.rangeRestrict f.rangeRestrict_surjective hG
      (Or.inr ((MonoidHom.ker_rangeRestrict f).symm ▸ hk)) hnorm

end Erdos1160

/--
info: 'Erdos1160.has_normal_eleven_of_card_five_hundred_twenty_eight' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.has_normal_eleven_of_card_five_hundred_twenty_eight
