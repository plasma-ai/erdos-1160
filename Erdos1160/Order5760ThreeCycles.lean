module

public import Erdos1160.Order5760ThreeLine
public import Erdos1160.PrimeCommutingOrbitFixedPoints
import Erdos1160.Order2520MoverGeneration
import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

open Subgroup MulAction Equiv

namespace Erdos1160

theorem exists_order5760_normalized_three_line {G : Type} [Group G] [Finite G]
    [IsSimpleGroup G] [Fact (Nat.Prime 5)] (hG : Nat.card G = 5760)
    (hn : Nat.card (Sylow 5 G) = 96) (P : Sylow 5 G) (s : Perm (Fin 16))
    (hs : s.cycleType = Multiset.replicate 5 3) :
    ∃ (L H : Subgroup G) (j : G →* Perm (Fin 16)), Nat.card L = 3 ∧ Nat.card H = 360 ∧
      L ≤ H ∧ (P : Subgroup G) ≤ H ∧ Function.Injective j ∧ L.map j = zpowers s ∧
      H.map j ≤ normalizer (zpowers s : Set (Perm (Fin 16))) := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨L, hL, hLC, hNH, hi⟩ := exists_three_line_of_simple_order5760_ninety_six_fives hG hn P
  let H := normalizer (L : Set G)
  have hH : Nat.card H = 360 := by
    have hh := H.card_mul_index
    change H.index = 16 at hi
    rw [hi, hG] at hh
    omega
  let X := G ⧸ H
  let f := MulAction.toPermHom G X
  have hh : H ≠ ⊤ := fun he => by rw [he, card_top, hG] at hH; contradiction
  have hc := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun he => hh (top_le_iff.mp (he ▸ H.normalCore_le)))
  have hf : Function.Injective f := (MonoidHom.ker_eq_bot_iff f).mp (H.normalCore_eq_ker.symm.trans hc)
  have hP : Nat.card P = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 1152) hG (by decide)).1
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 5 (by rw [hP])
  have hzp : zpowers (z : G) = P.toSubgroup := eq_of_le_of_card_ge (zpowers_le.mpr z.property)
    (by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hz, hP])
  have hfix : fixedPoints P X = {((1 : G) : X)} := by
    ext x
    constructor
    · intro hx
      exact (Order2520.coset_fixed_by_normalized_sylow P H hNH z hzp x).mp (hx z)
    · rintro rfl
      intro g
      exact QuotientGroup.eq.mpr (by simpa using H.inv_mem ((P.le_normalizer.trans hNH) g.property))
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' (G := L) 3 (by rw [hL])
  have htG : orderOf (t : G) = 3 := (Subgroup.orderOf_coe _).trans ht
  have htz : zpowers (t : G) = L := eq_of_le_of_card_ge (zpowers_le.mpr t.property)
    (by rw [Nat.card_zpowers, htG, hL])
  have hmod := card_fixedPoints_modEq_one_of_commutes (P := P) hP (by rw [hfix]; simp)
    (fun x : X => (t : G) • x) (by
      intro a x
      change (t : G) • ((a : G) • x) = (a : G) • ((t : G) • x)
      rw [← mul_smul, ← mul_smul, Subgroup.mem_centralizer_iff.mp (hLC t.property) a.val a.property])
  let e := (Finite.equivFin X).trans (finCongr (H.index_eq_card.symm.trans hi))
  let g := e.permCongrHom.toMonoidHom.comp f
  have hg : Function.Injective g := e.permCongrHom.injective.comp hf
  have ho : orderOf (g t) = 3 := (orderOf_injective g hg _).trans htG
  let w := g t
  have heq : Function.fixedPoints (fun x : X => (t : G) • x) ≃ Function.fixedPoints w :=
    e.subtypeEquiv (by
      intro a
      change (t : G) • a = a ↔ e ((t : G) • (e.symm (e a))) = e a
      rw [e.symm_apply_apply, e.injective.eq_iff])
  rw [Nat.card_congr heq] at hmod
  have htype := Perm.cycleType_of_pow_prime_eq_one (ho ▸ pow_orderOf_eq_one w)
  have hsum := w.sum_cycleType_le
  rw [Fintype.card_fin] at hsum
  have hfixcard := Perm.card_fixedPoints w
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card] at hfixcard
  have hsum3 : w.cycleType.sum = w.cycleType.card * 3 := by
    nth_rw 1 [htype]
    rw [Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id]
  have hne : w.cycleType.card ≠ 0 := by
    intro h
    have hb := Multiset.card_eq_zero.mp h
    have hw : w = 1 := Perm.cycleType_eq_zero.mp hb
    change orderOf w = 3 at ho
    simp [hw] at ho
  change Nat.card (Function.fixedPoints w) % 5 = 1 at hmod
  have hcc : w.cycleType.card = 5 := by omega
  rw [hcc] at htype
  obtain ⟨a, ha⟩ := isConj_iff.mp (Perm.isConj_iff_cycleType_eq.mpr (htype.trans hs.symm))
  let j := (MulAut.conj a).toMonoidHom.comp g
  have hj : Function.Injective j := (MulAut.conj a).injective.comp hg
  have hjt : j t = s := ha
  have hjL : L.map j = zpowers s := by rw [← htz, MonoidHom.map_zpowers, hjt]
  refine ⟨L, H, j, hL, hH, le_normalizer, P.le_normalizer.trans hNH, hj, hjL, ?_⟩
  rw [← hjL]
  exact L.le_normalizer_map j

end Erdos1160
