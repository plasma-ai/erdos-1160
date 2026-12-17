module

public import Erdos1160.NormalPrime

import Erdos1160.ElevenCycleNormalizerTwelve
import all Erdos1160.OrderFiveHundredTwentyEightSylow
import Erdos1160.Order1584SelfNormalizer
import Erdos1160.OrderTwoHundredSixtyFourCore
import Mathlib.GroupTheory.Transfer

/-!
# A normal Sylow eleven subgroup at order 1584
-/

@[expose] public section

open CategoryTheory Equiv

namespace Erdos1160

private theorem order1584_lift_normal_eleven {G H : FiniteGrp.{0}}
    (f : G →* H) (hf : Function.Surjective f)
    (hK : Nat.card f.ker = 3 ∨ Nat.card f.ker = 6 ∨ Nat.card f.ker = 12)
    (hH : HasNormalPrime 11 H) : HasNormalPrime 11 G := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  obtain ⟨N, hn, hN⟩ := hH
  let L := N.comap f
  let : L.Normal := hn.comap f
  let u : L →* N := (f.comp L.subtype).codRestrict N (fun x => x.property)
  have hu : Function.Surjective u := by
    intro n
    obtain ⟨x, hx⟩ := hf n.val
    exact ⟨⟨x, show f x ∈ N from hx.symm ▸ n.property⟩, Subtype.ext hx⟩
  have hle : f.ker ≤ L := MonoidHom.ker_le_comap f N
  have hker : u.ker = f.ker.subgroupOf L := by
    ext x
    change u x = 1 ↔ f x = 1
    exact Subtype.ext_iff
  have hprod := Subgroup.card_ker_mul_card_of_surjective hu
  rw [hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv, hN] at hprod
  have hL : Nat.card L = 11 * Nat.card f.ker := hprod.symm.trans (mul_comm _ _)
  have hP : ∃ P : Subgroup L, P.Normal ∧ Nat.card P = 11 := by
    by_cases h12 : Nat.card f.ker = 12
    · have hL132 : Nat.card L = 132 := by rw [hL, h12]
      exact exists_normal_eleven_of_card_one_hundred_thirty_two (FiniteGrp.of L) hL132
    have hlt : Nat.card f.ker < 11 := by omega
    exact exists_normal_prime_of_card_mul_of_lt (by decide : Nat.Prime 11) Nat.card_pos hlt hL
  obtain ⟨P, hp, hP⟩ := hP
  let T : Sylow 11 L := Sylow.ofCard P (by
    rcases hK with h | h | h <;> rw [hL, h, hP] <;> decide +kernel)
  let : P.Characteristic := T.characteristic_of_normal hp
  exact ⟨P.map L.subtype, inferInstance,
    (Subgroup.card_map_of_injective L.subtype_injective).trans hP⟩

private theorem order1584_eleven_of_twelve_sylows (G : FiniteGrp.{0}) (hG : Nat.card G = 1584)
    [Fact (Nat.Prime 11)] (hc : Nat.card (Sylow 11 G) = 12) : HasNormalPrime 11 G := by
  classical
  let P : Sylow 11 G := default
  have hP (Q : Sylow 11 G) : Nat.card Q = 11 ∧ Q.index = 144 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 144) hG (by decide)
  let X := Sylow 11 G
  let : Fintype X := Fintype.ofFinite X
  have hX : Fintype.card X = 12 := Nat.card_eq_fintype_card.symm.trans hc
  let f := MulAction.toPermHom G X
  let N := Subgroup.normalizer (P : Set G)
  have hle : f.ker ≤ N := by
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun x : Perm X => x P) (MonoidHom.mem_ker.mp hg)
  have hN : Nat.card N = 132 := by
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
  have hk132 : Nat.card f.ker ∣ 132 := huN ▸ dvd_mul_right _ _
  have hkd : Nat.card f.ker ∣ 12 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr hkprime).symm.dvd_of_dvd_mul_left
      hk132
  have hk3 : 3 ∣ Nat.card f.ker :=
    (Nat.prime_three.dvd_mul.mp (huN.symm ▸ (by decide : 3 ∣ 132))).resolve_right
      (fun h => (by decide : ¬ 3 ∣ 110) (h.trans hU))
  have htest : ∀ k : Fin 13, k.val ∣ 12 → 3 ∣ k.val → k.val = 3 ∨ k.val = 6 ∨ k.val = 12 := by
    decide +kernel
  have hk : Nat.card f.ker = 3 ∨ Nat.card f.ker = 6 ∨ Nat.card f.ker = 12 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hkd)⟩ hkd hk3
  have hprod := Subgroup.card_ker_mul_card_range f
  rw [hG] at hprod
  have hnormal : HasNormalPrime 11 (FiniteGrp.of f.range) := by
    rcases hk with h | h | h
    · have hRange : Nat.card f.range = 528 := by rw [h] at hprod; omega
      exact has_normal_eleven_of_card_five_hundred_twenty_eight _ hRange
    · have huCard : Nat.card u.range = 22 := by rw [h] at huN; omega
      have hRange : Nat.card f.range = 264 := by rw [h] at hprod; omega
      obtain ⟨b, hb⟩ := exists_odd_mem_order_twenty_two_eleven_normalizer hX C u.range hC huCard hu
      have hbRange : (b : Perm X) ∈ f.range := by
        obtain ⟨x, hx⟩ := b.property
        exact ⟨x, hx⟩
      exact has_normal_eleven_of_odd_permutation_group_order264 f.range hRange ⟨b, hbRange⟩ hb
    · have hRange : Nat.card f.range = 132 := by rw [h] at hprod; omega
      exact exists_normal_eleven_of_card_one_hundred_thirty_two _ hRange
  exact order1584_lift_normal_eleven (H := FiniteGrp.of f.range) f.rangeRestrict f.rangeRestrict_surjective
    ((MonoidHom.ker_rangeRestrict f).symm ▸ hk) hnormal

/-- Every group of order 1584 has a normal Sylow eleven subgroup. -/
theorem order1584_has_normal_eleven (G : FiniteGrp.{0}) (hG : Nat.card G = 1584) :
    HasNormalPrime 11 G := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 G := default
  have hP := sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 144) hG (by decide)
  have hd : Nat.card (Sylow 11 G) ∣ 144 := hP.2 ▸ P.card_dvd_index
  have htest : ∀ d : Fin 145, d.val ∣ 144 → d.val ≡ 1 [MOD 11] →
      d.val = 1 ∨ d.val = 12 ∨ d.val = 144 := by decide +kernel
  have hcases : Nat.card (Sylow 11 G) = 1 ∨ Nat.card (Sylow 11 G) = 12 ∨ Nat.card (Sylow 11 G) = 144 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 11 G)
  rcases hcases with h | h | h
  · let : Subsingleton (Sylow 11 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact ⟨P, P.normal_of_subsingleton, hP.1⟩
  · exact order1584_eleven_of_twelve_sylows G hG h
  · let N := Subgroup.normalizer (P : Set G)
    have hN : Nat.card N = 11 := by
      have hi : N.index = 144 := P.card_eq_index_normalizer.symm.trans h
      have he := N.card_mul_index
      rw [hi, hG] at he
      omega
    have hEq : (P : Subgroup G) = N :=
      Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer (hN.trans hP.1.symm).le
    let : IsCyclic P := isCyclic_of_prime_card hP.1
    have hCent : N ≤ Subgroup.centralizer (P : Set G) := by
      rw [← hEq]
      exact Subgroup.le_centralizer (H := (P : Subgroup G))
    let K := (MonoidHom.transferSylow P hCent).ker
    have hcomp := MonoidHom.ker_transferSylow_isComplement' P hCent
    have hK : Nat.card K = 144 := hcomp.index_eq_card.symm.trans hP.2
    exact (order1584_not_self_normalizing_of_normal_order144 P K hP.1 hK hEq.symm).elim

end Erdos1160

/-- info: 'Erdos1160.order1584_has_normal_eleven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1584_has_normal_eleven
