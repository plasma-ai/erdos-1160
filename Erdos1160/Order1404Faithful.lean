module

public import Erdos1160.Order1404Sylow

import Erdos1160.Order1404MarkedNormalizer
import Erdos1160.Order1404OddHall
import Erdos1160.Order1404CycleKernel
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The faithful degree-twenty-seven case at order 1404

The Sylow two subgroup of the marked stabilizer is cyclic if it keeps
the two thirteen-cycles separate. Otherwise it contains an odd involution
exchanging those cycles. Either case gives a normal Hall subgroup of order 351.
-/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

private theorem order1404_normalizer_sameCycle {d : Order1404Ambient}
    (hd : d ∈ normalizer (order1404CycleSubgroup : Set Order1404Ambient))
    {x y : Fin 27} (hxy : order1404Cycle.SameCycle x y) :
    order1404Cycle.SameCycle (d x) (d y) := by
  have hn : d * order1404Cycle * d⁻¹ ∈ zpowers order1404Cycle :=
    (Subgroup.mem_normalizer_iff.mp hd order1404Cycle).mp (mem_zpowers order1404Cycle)
  obtain ⟨k, hk⟩ := mem_zpowers_iff.mp hn
  have h : (order1404Cycle ^ k).SameCycle (d x) (d y) := by
    rw [hk]
    exact hxy.conj
  exact h.of_zpow

private theorem order1404_cycle_side (x : Fin 27) (hx : x ≠ 26) :
    order1404Cycle.SameCycle 0 x ∨ order1404Cycle.SameCycle 13 x := by
  have hx' : x.val < 26 := by
    have hlt := x.isLt
    have hne : x.val ≠ 26 := fun h => hx (Fin.ext h)
    omega
  by_cases h : x.val < 13
  · exact Or.inl ((order1404Cycle_sameCycle_zero x).mpr h)
  · exact Or.inr ((order1404Cycle_sameCycle_thirteen x).mpr ⟨by omega, hx'⟩)

private theorem order1404_sign_of_cycle_swap (d : Order1404Ambient)
    (hd : d ∈ normalizer (order1404CycleSubgroup : Set Order1404Ambient))
    (h26 : d 26 = 26) (hpow : d ^ 2 = 1) {b : Fin 27}
    (hb : ¬ order1404Cycle.SameCycle b (d b)) : Perm.sign d = -1 := by
  have hb26 : b ≠ 26 := by
    rintro rfl
    rw [h26] at hb
    exact hb .rfl
  have hdb26 : d b ≠ 26 := fun h => hb26 (d.injective (h.trans h26.symm))
  have hdbb : d (d b) = b := by
    have h := congrArg (fun v : Order1404Ambient => v b) hpow
    simpa only [pow_two, Perm.mul_apply, Perm.one_apply] using h
  have hfixed (x : Fin 27) : d x = x ↔ x = 26 := by
    refine ⟨fun hx => ?_, fun h => h ▸ h26⟩
    by_contra hn
    have hcases : order1404Cycle.SameCycle b x ∨ order1404Cycle.SameCycle (d b) x := by
      rcases order1404_cycle_side b hb26 with h₁ | h₁ <;>
        rcases order1404_cycle_side (d b) hdb26 with h₂ | h₂ <;>
        rcases order1404_cycle_side x hn with h₃ | h₃ <;>
        first
        | exact (hb (h₁.symm.trans h₂)).elim
        | exact Or.inl (h₁.symm.trans h₃)
        | exact Or.inr (h₂.symm.trans h₃)
    rcases hcases with hb₁ | hb₂
    · have h := order1404_normalizer_sameCycle hd hb₁
      rw [hx] at h
      exact hb (hb₁.trans h.symm)
    · have h := order1404_normalizer_sameCycle hd hb₂
      rw [hdbb, hx] at h
      exact hb (h.trans hb₂.symm)
  have hc : Nat.card (Function.fixedPoints d) = 1 := by
    apply Nat.card_eq_one_iff_exists.mpr
    exact ⟨⟨26, h26⟩, fun x => Subtype.ext ((hfixed x).mp x.property)⟩
  rw [Perm.sign_of_pow_two_eq_one hpow, Fintype.card_fin, ← Nat.card_eq_fintype_card, hc]
  decide +kernel

/-- A faithful group of order 1404 has a normal odd Hall subgroup. -/
theorem order1404_normal_odd_hall_of_faithful_action (G : FiniteGrp.{0}) (hG : Nat.card G = 1404)
    (h : HasFaithfulOrder1404SylowAction G) :
    ∃ T : Subgroup G, T.Normal ∧ Nat.card T = 351 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let P : Sylow 13 G := default
  obtain ⟨f, hf, hP, _, hmark⟩ := exists_order1404_marked_action G hG h.1 h.2 P
  let N := normalizer (P : Set G)
  let S : Sylow 2 N := default
  have hN : Nat.card N = 52 := card_order1404SylowNormalizer G hG h.1 P
  have hS : Nat.card S = 4 :=
    (sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 13) hN (by decide)).1
  let R := S.toSubgroup.map N.subtype
  have hR : Nat.card R = 4 := (card_map_of_injective N.subtype_injective).trans hS
  have hRN : R ≤ N := map_subtype_le S.toSubgroup
  let D := R.map f
  have hD : Nat.card D = 4 := (card_map_of_injective hf).trans hR
  by_cases hc : IsCyclic D
  · let : IsCyclic D := hc
    let Q : Sylow 2 G := Sylow.ofCard R (by rw [hR, hG]; decide +kernel)
    have hcQ : IsCyclic Q :=
      isCyclic_of_injective (R.equivMapOfInjective f hf).toMonoidHom
        (R.equivMapOfInjective f hf).injective
    exact order1404_normal_odd_hall_of_cyclic_sylow_two hG Q hcQ
  have hDnorm : D ≤ normalizer (order1404CycleSubgroup : Set Order1404Ambient) := by
    rw [← hP]
    exact (map_mono hRN).trans (le_normalizer_map f)
  have hDtwo : IsPGroup 2 D := IsPGroup.of_card (n := 2) hD
  have hmove : ∃ d ∈ D, ∃ x : Fin 27, ¬ order1404Cycle.SameCycle x (d x) := by
    by_contra! hkeep
    exact hc (isCyclic_of_preserves_order1404_cycles D order1404Cycle order1404Cycle_order
      hDtwo hDnorm hkeep)
  obtain ⟨d, hd, x, hx⟩ := hmove
  have hd4 : orderOf d ∣ 4 := hD ▸ D.orderOf_dvd_natCard hd
  have hcases : orderOf d = 1 ∨ orderOf d = 2 ∨ orderOf d = 4 := by
    have htest : ∀ k : Fin 5, k.val ∣ 4 → k.val = 1 ∨ k.val = 2 ∨ k.val = 4 := by decide +kernel
    exact htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd4)⟩ hd4
  have horder : orderOf d = 2 := by
    rcases hcases with ho | ho | ho
    · rw [orderOf_eq_one_iff.mp ho, Perm.one_apply] at hx
      exact (hx .rfl).elim
    · exact ho
    · exact (hc (isCyclic_iff_exists_orderOf_eq_natCard.mpr
        ⟨⟨d, hd⟩, (orderOf_coe (⟨d, hd⟩ : D)).symm.trans (ho.trans hD.symm)⟩)).elim
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hd
  have hfix : f g 26 = 26 := (hmark g).mpr (hRN hg)
  have hpow : (f g) ^ 2 = 1 := horder ▸ pow_orderOf_eq_one (f g)
  exact order1404_normal_odd_hall_of_odd_image hG f
    (order1404_sign_of_cycle_swap (f g) (hDnorm hd) hfix hpow hx)

end Erdos1160

/-- info: 'Erdos1160.order1404_normal_odd_hall_of_faithful_action' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1404_normal_odd_hall_of_faithful_action
