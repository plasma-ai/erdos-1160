module

public import Erdos1160.Order1260SimpleDivisors

import all Erdos1160.OrderOneHundredEighty
import all Erdos1160.OrderThreeHundredSixtyRadicalFree
import all Erdos1160.Order1260SimpleDivisors

/-!
# A solvable normal subgroup at order 1260

The Sylow seven action either gives a solvable kernel or forces a faithful
alternating action. Transfer handles the case of thirty-six Sylow subgroups.
-/

@[expose] public section

open CategoryTheory Equiv Subgroup
open scoped IsMulCommutative

namespace Erdos1160

private theorem exists_nontrivial_solvable_normal_of_normal_180 (G : FiniteGrp.{0})
    (K : Subgroup G) [K.Normal] (hK : Nat.card K = 180) :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Group.IsSolvable N := by
  rcases order_one_hundred_eighty_models (FiniteGrp.of K) hK with h | ⟨⟨e⟩⟩
  · obtain ⟨P, hPn, hP⟩ := h
    let : P.Normal := hPn
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let : IsCyclic P := isCyclic_of_prime_card hP
    have hKQ : Nat.card (K ⧸ P) = 36 := by
      have hp := P.card_mul_index
      rw [hP, P.index_eq_card] at hp
      change 5 * Nat.card (K ⧸ P) = Nat.card K at hp
      omega
    have hSQ : Group.IsSolvable (K ⧸ P) :=
      isSolvable_of_card_dvd_seventy_two (hKQ.symm ▸ (by decide : 36 ∣ 72))
    exact ⟨K, inferInstance, K.one_lt_card_iff_ne_bot.mp (hK.symm ▸ (by decide : 1 < 180)),
      (Group.isSolvable_iff_subgroup_quotient P).mpr ⟨inferInstance, hSQ⟩⟩
  · change K ≃* ThreeTimesAlternatingFive at e
    have hC : Nat.card (CyclicPrime 3) = 3 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    let : Nontrivial (CyclicPrime 3) := Finite.one_lt_card_iff_nontrivial.mp (hC.symm ▸ (by decide : 1 < 3))
    obtain ⟨a, ha⟩ := exists_ne (1 : CyclicPrime 3)
    let x : K := e.symm (a, 1)
    have hx : x ∈ center K := by
      rw [Subgroup.mem_center_iff]
      intro y
      apply e.injective
      simp only [map_mul, x, e.apply_symm_apply]
      exact Prod.ext (mul_comm _ _) ((mul_one _).trans (one_mul _).symm)
    have hx1 : x ≠ 1 := by
      intro h
      apply ha
      have hh := congrArg (fun y : K => (e y).1) h
      simpa [x] using hh
    let Z := (center K).map K.subtype
    have hZ : Z ≠ ⊥ := by
      intro h
      have hxZ : (x : G) ∈ Z := ⟨x, hx, rfl⟩
      exact hx1 (Subtype.ext (Subgroup.mem_bot.mp (h ▸ hxZ)))
    let f := (center K).equivMapOfInjective K.subtype K.subtype_injective
    let : Group.IsSolvable Z := Group.isSolvable_of_surjective (f := f.toMonoidHom) f.surjective
    exact ⟨Z, inferInstance, hZ, inferInstance⟩

set_option maxRecDepth 4000 in
/-- Every group of order 1260 has a nontrivial solvable normal subgroup. -/
theorem exists_nontrivial_solvable_normal_of_order1260 (G : FiniteGrp.{0})
    (hG : Nat.card G = 1260) : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Group.IsSolvable N := by
  classical
  by_contra hex
  have hrad (N : Subgroup G) (hN : N.Normal) (hs : Group.IsSolvable N) : N = ⊥ := by
    by_contra hb
    exact hex ⟨N, hN, hb, hs⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := default
  have hp (Q : Sylow 7 G) : Nat.card Q = 7 ∧ Q.index = 180 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 180) hG (by decide)
  have hd : Nat.card (Sylow 7 G) ∣ 180 := (hp P).2 ▸ P.card_dvd_index
  have hcases : ∀ d : Fin 181, (d : ℕ) ∣ 180 → (d : ℕ) ≡ 1 [MOD 7] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 15 ∨ (d : ℕ) = 36 := by decide +kernel
  have hc : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 15 ∨
      Nat.card (Sylow 7 G) = 36 :=
    hcases ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd
      (card_sylow_modEq_one 7 G)
  rcases hc with h | h | h
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
    have hbot := hrad P.toSubgroup P.normal_of_subsingleton inferInstance
    have hcard := (hp P).1
    rw [hbot, Subgroup.card_bot] at hcard
    contradiction
  · let X := Sylow 7 G
    let u := MulAction.toPermHom G X
    let M := Subgroup.normalizer (P : Set G)
    have hM : Nat.card M = 84 := by
      have hprod := M.card_mul_index
      change Nat.card M * (Subgroup.normalizer (P : Set G)).index = _ at hprod
      rw [← P.card_eq_index_normalizer, h, hG] at hprod
      omega
    have hKM : u.ker ≤ M := by
      intro x hx
      apply Sylow.smul_eq_iff_mem_normalizer.mp
      exact congrArg (fun f : Perm X => f P) (MonoidHom.mem_ker.mp hx)
    have hnd := not_dvd_card_sylow_action_ker_of_card_eq_prime (fun Q => (hp Q).1)
      (by rw [h]; decide)
    have hK84 : Nat.card u.ker ∣ 84 := hM ▸ Subgroup.card_dvd_of_le hKM
    have hK12 : Nat.card u.ker ∣ 12 :=
      ((Nat.prime_seven.coprime_iff_not_dvd.mpr hnd).symm.dvd_of_dvd_mul_left hK84)
    have hb := hrad u.ker inferInstance (isSolvable_of_card_dvd_seventy_two (hK12.trans (by decide)))
    have hinj : Function.Injective u := u.ker_eq_bot_iff.mp hb
    let e : X ≃ Fin 15 := (Finite.equivFin _).trans (finCongr h)
    let f := e.permCongrHom.toMonoidHom.comp u
    let s := Perm.sign.comp f
    have hsD : Nat.card s.range ∣ 2 := by
      rw [← Fintype.card_units_int, ← Nat.card_eq_fintype_card]
      exact s.range.card_subgroup_dvd_card
    have hsOne : Nat.card s.range = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp hsD with hOne | hTwo
      · exact hOne
      · have hprod := Subgroup.card_ker_mul_card_range s
        rw [hTwo, hG] at hprod
        have h630 : Nat.card s.ker = 630 := by omega
        have hsSolvable : Group.IsSolvable s.ker := by
          by_contra hn
          exact (by decide : ¬ 60 ∣ 630) (h630 ▸ sixty_dvd_card_of_nonsolvable_dvd_1260
            (h630.symm ▸ (by decide : 630 ∣ 1260)) hn)
        rw [hrad s.ker inferInstance hsSolvable, Subgroup.card_bot] at h630
        contradiction
    have hprod := Subgroup.card_ker_mul_card_range s
    rw [hsOne, mul_one] at hprod
    have hsTop := s.ker.eq_top_of_card_eq hprod
    have heven (x : G) : Perm.sign (f x) = 1 := by
      have hx : x ∈ s.ker := by
        rw [hsTop]
        exact Subgroup.mem_top x
      exact MonoidHom.mem_ker.mp hx
    have hM294 := normalizer_seven_dvd_of_faithful_even_fifteen_sylows
      (fun Q => (hp Q).1) e hinj heven P
    exact (by decide : ¬ 84 ∣ 294) (hM ▸ hM294)
  · let M := Subgroup.normalizer (P : Set G)
    have hM : Nat.card M = 35 := by
      have hprod := M.card_mul_index
      change Nat.card M * (Subgroup.normalizer (P : Set G)).index = _ at hprod
      rw [← P.card_eq_index_normalizer, h, hG] at hprod
      omega
    have hcentral := prime_sylow_normalizer_le_centralizer_of_coprime P (hp P).1
      (by rw [hM]; decide)
    let K := (MonoidHom.transferSylow P hcentral).ker
    have hK : Nat.card K = 180 :=
      (MonoidHom.ker_transferSylow_isComplement' P hcentral).index_eq_card.symm.trans (hp P).2
    exact hex (exists_nontrivial_solvable_normal_of_normal_180 G K hK)

end Erdos1160

/-- info: 'Erdos1160.exists_nontrivial_solvable_normal_of_order1260' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_nontrivial_solvable_normal_of_order1260
