module

public import Erdos1160.OrderOneThousandEightHundredFortyEightTransfer

import Erdos1160.FourSylowThree
import Erdos1160.PrimeCycleNormalizer
import Erdos1160.PrimeTimesSmaller
import Erdos1160.SylowCore

/-!
# Sylow eleven subgroups at order 1848

If there are twelve Sylow eleven subgroups, their permutation action
has kernel of order seven or fourteen. Its characteristic subgroup of
order seven is normal in the original group.
-/

@[expose] public section

open Equiv

namespace Erdos1160

private theorem has_normal_seven_of_twelve_sylow_eleven (G : FiniteGrp.{0})
    [Fact (Nat.Prime 11)] (hG : Nat.card G = 1848) (hc : Nat.card (Sylow 11 G) = 12)
    (hP : ∀ Q : Sylow 11 G, Nat.card Q = 11) : HasNormalPrime 7 G := by
  classical
  let P : Sylow 11 G := default
  let v := MulAction.toPermHom G (Sylow 11 G)
  let e : Sylow 11 G ≃ Fin 12 := (Finite.equivFin _).trans (finCongr hc)
  let f := e.permCongrHom.toMonoidHom.comp v
  have hker : f.ker = v.ker :=
    MonoidHom.ker_comp_of_injective v _ e.permCongrHom.injective
  let N := Subgroup.normalizer (P : Set G)
  have hle : f.ker ≤ N := by
    rw [hker]
    intro x hx
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun y : Perm (Sylow 11 G) => y P) (MonoidHom.mem_ker.mp hx)
  have hN : Nat.card N = 154 := by
    have h := N.card_mul_index
    have hi : N.index = 12 := P.card_eq_index_normalizer.symm.trans hc
    rw [hi, hG] at h
    omega
  have hK154 : Nat.card f.ker ∣ 154 := hN ▸ Subgroup.card_dvd_of_le hle
  have hKnot : ¬ 11 ∣ Nat.card f.ker := by
    rw [hker]
    exact not_dvd_card_sylow_action_ker_of_card_eq_prime hP (by rw [hc]; decide)
  let s := f.comp (P : Subgroup G).subtype
  have hsP : Nat.card s.ker ∣ 11 := by
    have h := s.ker.card_subgroup_dvd_card
    change Nat.card s.ker ∣ Nat.card P at h
    rwa [hP P] at h
  have hsmap : s.ker.map (P : Subgroup G).subtype ≤ f.ker := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  have hsker : Nat.card s.ker = 1 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hsP with h | h
    · exact h
    · have hm := Subgroup.card_map_of_injective (K := s.ker) (P : Subgroup G).subtype_injective
      exact (hKnot (hm.trans h ▸ Subgroup.card_dvd_of_le hsmap)).elim
  let C := (P : Subgroup G).map f
  have hC : Nat.card C = 11 := by
    have h := Subgroup.card_ker_mul_card_range s
    rw [hsker, one_mul, hP P] at h
    rwa [show s.range = C by
      change (f.comp (P : Subgroup G).subtype).range = _
      rw [MonoidHom.range_comp, Subgroup.range_subtype]] at h
  let u := f.comp N.subtype
  have hu : u.range ≤ Subgroup.normalizer (C : Set (Perm (Fin 12))) := by
    change (f.comp N.subtype).range ≤ _
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    exact Subgroup.le_normalizer_map f
  have hU : Nat.card u.range ∣ 110 := (Subgroup.card_dvd_of_le hu).trans
    (card_normalizer_of_prime_cycle_dvd (p := 11) C hC)
  have hcard : Nat.card u.ker = Nat.card f.ker :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  have huN := Subgroup.card_ker_mul_card_range u
  rw [hcard, hN] at huN
  have hK14 : Nat.card f.ker ∣ 14 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 11)).mpr hKnot).symm.dvd_of_dvd_mul_left
      hK154
  have hK7 : 7 ∣ Nat.card f.ker := by
    have hprod : 7 ∣ Nat.card f.ker * Nat.card u.range := by rw [huN]; decide
    exact (Nat.prime_seven.dvd_mul.mp hprod).resolve_right
      (fun h => (by decide : ¬ 7 ∣ 110) (h.trans hU))
  have htest : ∀ k : Fin 15, k.val ∣ 14 → 7 ∣ k.val → k.val = 7 ∨ k.val = 14 := by
    decide +kernel
  have hKcases : Nat.card f.ker = 7 ∨ Nat.card f.ker = 14 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hK14)⟩ hK14 hK7
  obtain ⟨m, hm, hK⟩ : ∃ m : ℕ, (m = 1 ∨ m = 2) ∧ Nat.card f.ker = 7 * m := by
    rcases hKcases with h | h
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨2, Or.inr rfl, h⟩
  obtain ⟨R, hRnormal, hR⟩ :=
    exists_normal_prime_of_card_mul_of_lt Nat.prime_seven (by omega) (by omega) hK
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let S : Sylow 7 f.ker := Sylow.ofCard R (by
    rcases hm with hm | hm <;> rw [hK, hm, hR] <;> decide +kernel)
  let : R.Characteristic := S.characteristic_of_normal hRnormal
  exact ⟨R.map f.ker.subtype, inferInstance,
    (Subgroup.card_map_of_injective f.ker.subtype_injective).trans hR⟩

/-- A group of order 1848 has a normal subgroup of order seven or eleven. -/
theorem order1848_has_normal_seven_or_eleven (G : FiniteGrp.{0}) (hG : Nat.card G = 1848) :
    HasNormalPrime 7 G ∨ HasNormalPrime 11 G := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let P : Sylow 11 G := default
  have hP (Q : Sylow 11 G) : Nat.card Q = 11 ∧ Q.index = 168 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 168) hG (by decide)
  have hd : Nat.card (Sylow 11 G) ∣ 168 := (hP P).2 ▸ P.card_dvd_index
  have htest : ∀ d : Fin 169, d.val ∣ 168 → d.val ≡ 1 [MOD 11] →
      d.val = 1 ∨ d.val = 12 ∨ d.val = 56 := by
    decide +kernel
  have hcases : Nat.card (Sylow 11 G) = 1 ∨ Nat.card (Sylow 11 G) = 12 ∨
      Nat.card (Sylow 11 G) = 56 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 11 G)
  rcases hcases with h1 | h12 | h56
  · let : Subsingleton (Sylow 11 G) := Finite.card_le_one_iff_subsingleton.mp h1.le
    exact Or.inr ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  · exact Or.inl (has_normal_seven_of_twelve_sylow_eleven G hG h12 fun Q => (hP Q).1)
  · have hN : Nat.card (Subgroup.normalizer (P : Set G)) = 33 := by
      have h := (Subgroup.normalizer (P : Set G)).card_mul_index
      rw [← P.card_eq_index_normalizer, h56, hG] at h
      omega
    exact Or.inr (has_normal_eleven_of_order1848_normalizer_card_thirty_three P (hP P) hN)

/--
info: 'Erdos1160.order1848_has_normal_seven_or_eleven' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms order1848_has_normal_seven_or_eleven

end Erdos1160
