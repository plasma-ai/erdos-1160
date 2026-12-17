module

public import Erdos1160.NormalPrime
public import Erdos1160.SemidirectExtensionSection

import all Erdos1160.OrderNineOverTwoGroup

/-!
# Faithful actions of Hall subgroups of order nine
-/

@[expose] public section

namespace Erdos1160

open SemidirectProduct Subgroup

/-- The lifted subgroup of order nine acts faithfully on the kernel
when the ambient group has no normal subgroup of order three or nine. -/
theorem hall_nine_action_injective {N H T : Type} [Group N] [Group H] [Finite H] [Group T]
    {E : FiniteGrp.{0}} {φ : T →* MulAut H} {a : ℕ}
    (hE : Nat.card E = 2 ^ a * 9) (hH : Nat.card H = 9)
    (hthree : ¬ HasNormalPrime 3 E)
    (hnine : ¬ ∃ L : Subgroup E, L.Normal ∧ Nat.card L = 9)
    (S : GroupExtension N E (H ⋊[φ] T)) (D : S.SemidirectSection) :
    Function.Injective (S.conjAct.comp D.normalLift) := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let U : Subgroup (H ⋊[φ] T) := (SemidirectProduct.inl : H →* H ⋊[φ] T).range
  let : U.Normal := by
    change (SemidirectProduct.inl (φ := φ)).range.Normal
    rw [SemidirectProduct.range_inl_eq_ker_rightHom]
    infer_instance
  let W := U.comap S.rightHom
  let : W.Normal := Subgroup.normal_comap S.rightHom
  let α : H →* W := D.normalLift.codRestrict W fun h =>
    ⟨h, (D.normalLift_rightHom h).symm⟩
  have hα : Function.Injective α := by
    intro a b h
    apply SemidirectProduct.inl_injective (φ := φ)
    rw [← D.normalLift_rightHom a, ← D.normalLift_rightHom b]
    exact congrArg (fun (w : W) => S.rightHom (w : E)) h
  let f := S.conjAct.comp D.normalLift
  by_contra hf
  have hker : f.ker ≠ ⊥ := fun h => hf ((MonoidHom.ker_eq_bot_iff f).mp h)
  have hkerOne : Nat.card f.ker ≠ 1 := fun h => hker (f.ker.eq_bot_of_card_eq h)
  have hkerNine : Nat.card f.ker ∣ 9 := hH ▸ f.ker.card_subgroup_dvd_card
  have hkerThree : 3 ∣ Nat.card f.ker := by
    rcases eq_three_or_nine_of_dvd_nine_of_ne_one hkerNine hkerOne with h | h
    · exact h.symm ▸ dvd_rfl
    · exact h.symm ▸ (by decide : 3 ∣ 9)
  let C := f.ker.map α
  have hCW : C ≤ center W := by
    rintro _ ⟨h, hh, rfl⟩
    apply mem_center_iff.mpr
    intro x
    have hx : S.rightHom (x : E) ∈ U := x.property
    obtain ⟨a, ha⟩ := hx
    have hxker : (x : E) * (D.normalLift a)⁻¹ ∈ S.inl.range := by
      rw [S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
        D.normalLift_rightHom, ha, mul_inv_cancel]
    obtain ⟨n, hn⟩ := hxker
    have hx' : (x : E) = S.inl n * D.normalLift a := by
      rw [hn, inv_mul_cancel_right]
    have hAct : S.conjAct (D.normalLift h) = 1 := MonoidHom.mem_ker.mp hh
    have hncomm : Commute (D.normalLift h) (S.inl n) := by
      apply mul_inv_eq_iff_eq_mul.mp
      have hc := S.inl_conjAct_comm (e := D.normalLift h) (n := n)
      rw [hAct, MulAut.one_apply] at hc
      exact hc.symm
    have hAb := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 3)
      (show Nat.card H = 3 ^ 2 from hH)
    have hha : Commute h a := hAb.is_comm.comm h a
    have hacomm : Commute (D.normalLift h) (D.normalLift a) := hha.map D.normalLift
    apply Subtype.ext
    change (x : E) * D.normalLift h = D.normalLift h * (x : E)
    rw [hx']
    exact (hncomm.mul_right hacomm).eq.symm
  have hCcard : Nat.card C = Nat.card f.ker := Subgroup.card_map_of_injective hα
  have hcenter : 3 ∣ Nat.card (center W) :=
    (hCcard.symm ▸ hkerThree).trans (Subgroup.card_dvd_of_le hCW)
  let P : Sylow 3 (center W) := Classical.choice inferInstance
  have hPthree := P.dvd_card_of_dvd_card hcenter
  have hPdiv : Nat.card P ∣ 2 ^ a * 9 := hE ▸
    (P : Subgroup (center W)).card_subgroup_dvd_card.trans
      ((center W).card_subgroup_dvd_card.trans W.card_subgroup_dvd_card)
  obtain ⟨k, hk⟩ := P.isPGroup'.exists_card_eq
  have hcop : (Nat.card P).Coprime (2 ^ a) :=
    hk ▸ ((by decide : Nat.Coprime 3 2).pow_right a).pow_left k
  have hPnine : Nat.card P ∣ 9 := hcop.dvd_of_dvd_mul_left hPdiv
  have hPone : Nat.card P ≠ 1 := fun h => (by decide : ¬ 3 ∣ 1) (h ▸ hPthree)
  let : (P : Subgroup (center W)).Characteristic := P.characteristic_of_normal inferInstance
  let L₀ := (P : Subgroup (center W)).map (center W).subtype
  let : L₀.Characteristic := inferInstance
  let L := L₀.map W.subtype
  have hL : Nat.card L = Nat.card P :=
    (Subgroup.card_map_of_injective W.subtype_injective).trans
      (Subgroup.card_map_of_injective (center W).subtype_injective)
  rcases eq_three_or_nine_of_dvd_nine_of_ne_one hPnine hPone with h | h
  · exact hthree ⟨L, inferInstance, hL.trans h⟩
  · exact hnine ⟨L, inferInstance, hL.trans h⟩

/-- The faithful Hall action at order 1152. -/
theorem order1152_hall_action_injective {N H T : Type} [Group N] [Group H] [Finite H] [Group T]
    {E : FiniteGrp.{0}} {φ : T →* MulAut H}
    (hE : Nat.card E = 1152) (hH : Nat.card H = 9)
    (hthree : ¬ HasNormalPrime 3 E)
    (hnine : ¬ ∃ L : Subgroup E, L.Normal ∧ Nat.card L = 9)
    (S : GroupExtension N E (H ⋊[φ] T)) (D : S.SemidirectSection) :
    Function.Injective (S.conjAct.comp D.normalLift) :=
  hall_nine_action_injective (a := 7) hE hH hthree hnine S D

end Erdos1160

/-- info: 'Erdos1160.order1152_hall_action_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1152_hall_action_injective
