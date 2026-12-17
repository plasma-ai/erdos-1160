module

public import Erdos1160.Order4032SharedLineMover
public import Erdos1160.Order4032SharedLines
public import Erdos1160.Order4032NormalFourLift
import all Erdos1160.OrderSeventyTwoSylow

/-! # The four-point quotient at a shared ternary line -/

@[expose] public section

open Equiv Subgroup

namespace Erdos1160

private theorem order4032_local_symmetric_quotient {H : Type*} [Group H] [Finite H]
    [Fact (Nat.Prime 3)] (hH : Nat.card H = 72) (hc : Nat.card (Sylow 3 H) = 4)
    (Q : Sylow 3 H) (L : Subgroup H) [L.Normal] (hL : Nat.card L = 3)
    (hm : ∃ k ∈ normalizer (Q : Set H), ∃ w ∈ Q.toSubgroup, k * w * k⁻¹ * w⁻¹ ∉ L) :
    ∃ f : H →* Perm (Fin 4), Function.Surjective f ∧ f.ker = L := by
  classical
  let u := MulAction.toPermHom H (Sylow 3 H)
  let e : Sylow 3 H ≃ Fin 4 := (Finite.equivFin _).trans (finCongr hc)
  let f := e.permCongrHom.toMonoidHom.comp u
  have hker : f.ker = u.ker := by
    ext x
    change e.permCongrHom (u x) = 1 ↔ u x = 1
    rw [← map_one e.permCongrHom, e.permCongrHom.injective.eq_iff]
  have hLp : IsPGroup 3 L := IsPGroup.of_card (n := 1) hL
  have hLK : L ≤ f.ker := by
    rw [hker]
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply Perm.ext
    intro R
    exact Sylow.smul_eq_iff_mem_normalizer.mpr (R.le_normalizer (hLp.le_sylow_of_normal R hx))
  let B := normalizer (Q : Set H)
  have hKB : f.ker ≤ B := by
    rw [hker]
    intro x hx
    exact Sylow.smul_eq_iff_mem_normalizer.mp
      (congrArg (fun v : Perm (Sylow 3 H) => v Q) (MonoidHom.mem_ker.mp hx))
  have hB : Nat.card B = 18 := by
    have h := (normalizer (Q : Set H)).card_mul_index
    rw [← Q.card_eq_index_normalizer, hc, hH] at h
    change Nat.card B * 4 = 72 at h
    omega
  have hKdvd : Nat.card f.ker ∣ 18 := hB ▸ card_dvd_of_le hKB
  have hnot : ¬ 9 ∣ Nat.card f.ker := hker ▸ not_nine_dvd_sylow_three_action_kernel hH hc
  have hS : Nat.card (Perm (Fin 4)) = 24 := by rw [Nat.card_perm, Nat.card_fin]; decide
  have hle : Nat.card f.range ≤ 24 := hS ▸
    Nat.card_le_card_of_injective f.range.subtype Subtype.val_injective
  have hprod := Subgroup.card_ker_mul_card_range f
  rw [hH] at hprod
  have hcases : Nat.card f.ker = 3 ∨ Nat.card f.ker = 6 := by
    have hb := Nat.le_of_dvd (by decide : 0 < 18) hKdvd
    interval_cases h : Nat.card f.ker
    all_goals norm_num [h] at *
    all_goals omega
  rcases hcases with h3 | h6
  · rw [h3] at hprod
    have htop : f.range = ⊤ := f.range.eq_top_of_card_eq (by omega)
    exact ⟨f, MonoidHom.range_eq_top.mp htop,
      (eq_of_le_of_card_ge hLK ((h3.trans hL.symm).le)).symm⟩
  · obtain ⟨k, hk, w, hw, hn⟩ := hm
    have hBmap : Nat.card (B.map f) = 3 := by
      have ha := (f.ker.subgroupOf B).card_mul_index
      rw [(Nat.card_congr (subgroupOfEquivOfLe hKB).toEquiv).trans h6,
        show (f.ker.subgroupOf B).index = Nat.card (B.map f) from relIndex_ker B f, hB] at ha
      omega
    let : IsCyclic (B.map f) := isCyclic_of_prime_card hBmap
    let k' : B.map f := ⟨f k, ⟨k, hk, rfl⟩⟩
    let w' : B.map f := ⟨f w, ⟨w, Q.le_normalizer hw, rfl⟩⟩
    have hcomm : Commute (f k) (f w) := congrArg Subtype.val
      (IsCyclic.isMulCommutative.is_comm.comm k' w')
    have hzk : k * w * k⁻¹ * w⁻¹ ∈ f.ker := MonoidHom.mem_ker.mpr (by
      simp only [map_mul, map_inv, hcomm.eq, mul_inv_cancel_right, mul_inv_cancel])
    have hzq : k * w * k⁻¹ * w⁻¹ ∈ Q := Q.mul_mem
      ((mem_normalizer_iff.mp hk w).mp hw) (Q.inv_mem hw)
    let I := f.ker ⊓ Q.toSubgroup
    have hQ : Nat.card Q.toSubgroup = 9 :=
      (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 8) hH (by decide)).1
    have hd := Nat.dvd_gcd
      (show Nat.card I ∣ 6 from h6 ▸ card_dvd_of_le (show I ≤ f.ker from inf_le_left))
      (show Nat.card I ∣ 9 from hQ ▸ card_dvd_of_le (show I ≤ Q.toSubgroup from inf_le_right))
    have hIL : L = I := eq_of_le_of_card_ge (le_inf hLK (hLp.le_sylow_of_normal Q))
      (hL.symm ▸ Nat.le_of_dvd (by decide : 0 < 3) hd)
    exact (hn (hIL.symm ▸ (show k * w * k⁻¹ * w⁻¹ ∈ I from ⟨hzk, hzq⟩))).elim

/-- A simple group of order 4032 with 112 Sylow threes and order-fourteen
seven-normalizers has a proper subgroup of index at most 28. -/
theorem order4032_small_index_of_shared_three {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    [Fact (Nat.Prime 3)] [Fact (Nat.Prime 7)] (hG : Nat.card G = 4032)
    (h3 : Nat.card (Sylow 3 G) = 112)
    (h7 : ∀ T : Sylow 7 G, Nat.card (normalizer (T : Set G)) = 14) :
    Order4032SmallIndex G := by
  classical
  by_contra hn
  obtain ⟨P, R, L, hPR, hL, hLP, hLR⟩ := order4032_exists_shared_line hG h3
  obtain ⟨hH, hfour⟩ := order4032_shared_normalizer_of_no_small_index hG hn h7 hPR L hL hLP hLR
  obtain ⟨k, hkP, hkL, w, hw, hm⟩ := order4032_exists_shared_line_mover hG h3 P L hL hLP hH hfour
  let H := normalizer (L : Set G)
  have hP := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 448) hG (by decide)).1
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3) hP
  have hPH : P.toSubgroup ≤ H := (le_centralizer_iff.mp (hLP.trans P.le_centralizer)).trans
    (centralizer_le_normalizer _)
  let Q := P.subtype hPH
  let D := L.subgroupOf H
  have hD : Nat.card D = 3 := (Nat.card_congr (subgroupOfEquivOfLe L.le_normalizer).toEquiv).trans hL
  let a : H := ⟨k, hkL⟩
  let b : H := ⟨w, hPH hw⟩
  have ha : a ∈ normalizer (Q : Set H) := by
    rw [← show (normalizer (P : Set G)).subgroupOf H = normalizer (Q : Set H) from subgroupOf_normalizer_eq hPH]
    exact hkP
  obtain ⟨f, hf, he⟩ := order4032_local_symmetric_quotient hH hfour Q D hD ⟨a, ha, b, hw, hm⟩
  exact hn (order4032_small_index_of_symmetric_quotient hG H L hH hL L.le_normalizer f hf he)

end Erdos1160
