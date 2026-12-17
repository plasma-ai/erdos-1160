module

public import Erdos1160.Order10944Cosets
import Erdos1160.Order10944Generators
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.Perm.Centralizer

public section

open Equiv Subgroup MulAction
namespace Erdos1160.Order10944

local instance order10944FixedPointsPrime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance order10944FixedPointsPrime19 : Fact (Nat.Prime 19) := ⟨by decide⟩

/-- An order-three normalizer element fixes at most three points on three free nineteen-cycles. -/
theorem fixed_three_le (G : FiniteGrp.{0}) (ρ : G →* Perm (Fin 57)) (hρ : Function.Injective ρ)
    (hfree : ∀ z : G, orderOf z = 19 → ∀ x, ρ z x ≠ x)
    (P : Sylow 19 G) (hP : Nat.card P = 19) (u : G) (hu : orderOf u = 3)
    (hn : u ∈ normalizer (P : Set G)) : Nat.card (Function.fixedPoints (ρ u)) ≤ 3 := by
  classical
  let X := Fin 57
  let : MulAction G X := MulAction.compHom X ρ
  let φ := P.toSubgroup.normalizerMonoidHom ⟨u, hn⟩
  have hmove (a : P) (x : X) : u • (a • x) = (φ a) • (u • x) := by
    change ρ u (ρ (a : G) x) = ρ (u * (a : G) * u⁻¹) (ρ u x)
    simp only [← Perm.mul_apply, ← map_mul, inv_mul_cancel_right]
  have haord (a : P) (ha : a ≠ 1) : orderOf a = 19 := by
    have hd := orderOf_dvd_natCard a
    change orderOf a ∣ Nat.card P.toSubgroup at hd
    rw [hP] at hd
    exact ((Nat.dvd_prime (by decide : Nat.Prime 19)).mp hd).resolve_left (fun he => ha (orderOf_eq_one_iff.mp he))
  have hinj (x : X) : Function.Injective (fun a : P => a • x) := by
    intro a b h
    by_contra hab
    let c := b⁻¹ * a
    have hc : c ≠ 1 := fun he => hab (inv_mul_eq_one.mp he).symm
    have hfix : c • x = x := by simp only [c, mul_smul, h, inv_smul_smul]
    exact hfree (c : G) ((Subgroup.orderOf_coe c).trans (haord c hc)) x hfix
  let Y := Function.fixedPoints (ρ u)
  by_cases hφ : φ = 1
  · let S : SubMulAction P X := {
      carrier := Y
      smul_mem' := by
        intro a x hx
        change u • (a • x) = a • x
        rw [hmove, show u • x = x from hx, hφ]
        rfl }
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) 19 (by rw [hP])
    have hempty : IsEmpty (fixedPoints P S) := ⟨fun x => by
      have he := mem_fixedPoints.mp x.property z
      have he' := congrArg (fun y : S => y.val) he
      exact hfree (z : G) ((Subgroup.orderOf_coe z).trans hz) x.val.val he'⟩
    have h19 := P.isPGroup'.card_modEq_card_fixedPoints S
    rw [@Nat.card_of_isEmpty (fixedPoints P S) hempty] at h19
    change Nat.card Y % 19 = 0 at h19
    let w := ρ u
    have hw : orderOf w = 3 := (orderOf_injective ρ hρ _).trans hu
    have htype := Perm.cycleType_of_pow_prime_eq_one (hw ▸ pow_orderOf_eq_one w)
    have hsize := w.sum_cycleType_le
    rw [Fintype.card_fin, htype, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hsize
    have he : Nat.card Y = 57 - w.cycleType.card * 3 := by
      rw [Nat.card_eq_fintype_card, Perm.card_fixedPoints, Fintype.card_fin, htype,
        Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, Multiset.card_replicate]
    have hpos : 0 < w.cycleType.card := Perm.card_cycleType_pos.mpr (fun he => by
      rw [he, orderOf_one] at hw; contradiction)
    change Nat.card Y ≤ 3
    omega
  · have hsingle (a : P) (ha : φ a = a) : a = 1 := by
      by_contra han
      have htop : zpowers a = ⊤ := eq_of_le_of_card_ge le_top (by
        rw [card_top, Nat.card_zpowers, haord a han]; exact hP.le)
      apply hφ
      ext b
      have hb : b ∈ zpowers a := htop ▸ mem_top b
      obtain ⟨k, rfl⟩ := hb
      rw [map_zpow, ha]
      rfl
    let f (s : P × Y) : X := s.1 • s.2.val
    have hf : Function.Injective f := by
      rintro ⟨a,x⟩ ⟨b,y⟩ he
      change a • x.val = b • y.val at he
      let c := b⁻¹ * a
      have hxy : c • x.val = y.val := by simp only [c, mul_smul, he, inv_smul_smul]
      have hx : u • x.val = x.val := x.property
      have hy : u • y.val = y.val := y.property
      have hc : φ c = c := hinj x.val (calc
        (φ c) • x.val = (φ c) • (u • x.val) := congrArg (fun w => (φ c) • w) hx.symm
        _ = u • (c • x.val) := (hmove c x.val).symm
        _ = c • x.val := by rw [hxy, hy])
      have hab : a = b := (inv_mul_eq_one.mp (hsingle c hc)).symm
      subst b
      exact Prod.ext rfl (Subtype.ext ((MulAction.injective a) he))
    have hc := Nat.card_le_card_of_injective f hf
    rw [Nat.card_prod, hP, Nat.card_fin] at hc
    change Nat.card Y ≤ 3
    omega

end Erdos1160.Order10944
