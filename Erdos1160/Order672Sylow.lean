module

public import Erdos1160.FourSylowThree
public import Mathlib.GroupTheory.Perm.Fin

import all Erdos1160.OrderFiveHundredFourSimpleIndex

/-!
# The action on Sylow seven subgroups at order 672
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

/-- At order 672 a nonnormal Sylow seven subgroup gives an action on eight
points whose kernel has order two, four, six, or twelve. -/
theorem order672_sylow_seven_action {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 672) (hnorm : ¬ ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 7) :
    ∃ f : G →* Perm (Fin 8),
      Nat.card f.ker = 2 ∨ Nat.card f.ker = 4 ∨ Nat.card f.ker = 6 ∨ Nat.card f.ker = 12 := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := default
  have hP (Q : Sylow 7 G) : Nat.card Q = 7 ∧ Q.index = 96 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 96) hG (by decide)
  have hc : Nat.card (Sylow 7 G) = 8 := by
    have hd : Nat.card (Sylow 7 G) ∣ 96 := (hP P).2 ▸ P.card_dvd_index
    have hb := Nat.le_of_dvd (by decide : 0 < 96) hd
    have hm := card_sylow_modEq_one 7 G
    have htest : ∀ i : Fin 97, i.val ∣ 96 → i.val ≡ 1 [MOD 7] → i.val = 1 ∨ i.val = 8 := by
      decide +kernel
    rcases htest ⟨_, Nat.lt_succ_of_le hb⟩ hd hm with h | h
    · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp h.le
      exact (hnorm ⟨P, P.normal_of_subsingleton, (hP P).1⟩).elim
    · exact h
  let u := MulAction.toPermHom G (Sylow 7 G)
  let e : Sylow 7 G ≃ Fin 8 := (Finite.equivFin (Sylow 7 G)).trans (finCongr hc)
  let f := e.permCongrHom.toMonoidHom.comp u
  have hfker : f.ker = u.ker := by
    ext x
    change e.permCongrHom (u x) = 1 ↔ u x = 1
    rw [← map_one e.permCongrHom, e.permCongrHom.injective.eq_iff]
  let N := normalizer (P : Set G)
  have hKN : f.ker ≤ N := by
    rw [hfker]
    intro x hx
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun v : Perm (Sylow 7 G) => v P) (MonoidHom.mem_ker.mp hx)
  have hN : Nat.card N = 84 := by
    have h := N.card_mul_index
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    omega
  have hnot : ¬ 7 ∣ Nat.card f.ker := by
    rw [hfker]
    exact not_dvd_card_sylow_action_ker_of_card_eq_prime (fun Q => (hP Q).1) (by rw [hc]; decide)
  have hcop : (Nat.card f.ker).Coprime 7 :=
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_seven).mpr hnot).symm
  have hk84 : Nat.card f.ker ∣ 84 := hN ▸ card_dvd_of_le hKN
  have hk12 : Nat.card f.ker ∣ 12 := hcop.dvd_of_dvd_mul_left (show Nat.card f.ker ∣ 7 * 12 from hk84)
  let C := (P : Subgroup G).map f
  have hdis : Disjoint f.ker (P : Subgroup G) :=
    disjoint_of_coprime_natCard (by rw [(hP P).1]; exact hcop)
  have hInjective : Function.Injective (f.domRestrict (P : Subgroup G)) := by
    rw [← MonoidHom.ker_eq_bot_iff _, MonoidHom.ker_domRestrict, subgroupOf_eq_bot]
    exact hdis
  have hC : Nat.card C = 7 := by
    change Nat.card ((P : Subgroup G).map f) = 7
    rw [← MonoidHom.domRestrict_range,
      ← Nat.card_congr (MonoidHom.ofInjective hInjective).toEquiv]
    exact (hP P).1
  let S := N.map f
  have hSle : S ≤ normalizer (C : Set (Perm (Fin 8))) := le_normalizer_map f
  have hS : Nat.card S ∣ 42 := (card_dvd_of_le hSle).trans
    (card_normalizer_order_seven_perm_eight_dvd C hC)
  have hprod : Nat.card f.ker * Nat.card S = 84 := by
    have h := card_ker_mul_card_range (f.comp N.subtype)
    rw [MonoidHom.range_comp, range_subtype] at h
    change Nat.card (f.ker.subgroupOf N) * Nat.card S = Nat.card N at h
    rw [Nat.card_congr (subgroupOfEquivOfLe hKN).toEquiv, hN] at h
    exact h
  have hcases : ∀ k : Fin 13, ∀ s : Fin 43, s.val ∣ 42 → k.val * s.val = 84 →
      k.val = 2 ∨ k.val = 4 ∨ k.val = 6 ∨ k.val = 12 := by
    decide +kernel
  exact ⟨f, hcases ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hk12)⟩
    ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hS)⟩ hS hprod⟩

end Erdos1160

/-- info: 'Erdos1160.order672_sylow_seven_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order672_sylow_seven_action
