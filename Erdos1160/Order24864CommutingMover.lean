module

public import Erdos1160.Order24864SylowAction
public import Erdos1160.Order1040SylowFixedPoints
import all Erdos1160.Order1040SylowFixedPoints
import Erdos1160.SylowCore

/-! # An inverting point stabilizer and a commuting fixed-point-free mover -/

@[expose] public section

open MulAction Subgroup

namespace Erdos1160.Order24864

local instance commutingMoverTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance commutingMoverThirtySeven : Fact (Nat.Prime 37) := ⟨by decide⟩

theorem exists_commuting_mover {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hc : Nat.card G = 24864) (hns : ¬ Group.IsSolvable G) (P : Sylow 37 G) :
    ∃ t w : G, orderOf t = 2 ∧ t • P = P ∧ InvertsSubgroup t P.toSubgroup ∧
      Nat.card (fixedBy (Sylow 37 G) t) = 4 ∧ orderOf w = 2 ∧
      (∀ Q : Sylow 37 G, w • Q ≠ Q) ∧ Commute t w ∧
      (Nat.card (fixedBy (Sylow 37 G) (w*t)) = 0 ∨ Nat.card (fixedBy (Sylow 37 G) (w*t)) = 4) := by
  classical
  let X := Sylow 37 G
  let H := stabilizer G P
  obtain ⟨hP,hX,hH⟩ := sylow_data hc hns P
  obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' (G := H) 2 (by rw [show Nat.card H = 222 from hH]; decide)
  let t : G := v
  have ht : orderOf t = 2 := (Subgroup.orderOf_coe v).trans hv
  have htP : t • P = P := v.property
  have ht2 : t ^ 2 = 1 := ht ▸ pow_orderOf_eq_one t
  have ht4 := (involution_fixed hc hns ht).resolve_left
    (Nat.card_pos_iff.mpr ⟨⟨⟨P,htP⟩⟩, inferInstance⟩).ne'
  have hinv := (involution_centralizes_or_inverts_prime_subgroup P.toSubgroup hP ht2
    (Sylow.smul_eq_iff_mem_normalizer.mp htP)).resolve_left (fun h => by
    have hz := card_fixedBy_sylow_modEq_one_of_centralizes P hP h
    rw [ht4] at hz
    exact (by decide : ¬ 4 ≡ 1 [MOD 37]) hz)
  have hk : IsPGroup 2 (zpowers t) := IsPGroup.of_card (n := 1) ((Nat.card_zpowers t).trans ht)
  obtain ⟨S, hS⟩ := hk.exists_le_sylow
  have hs32 : Nat.card S = 32 := (sylow_card_index_of_card_eq_prime_pow_mul S (a := 5) (k := 777)
    hc (by decide)).1
  let : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by rw [hs32]; decide)
  let Z := center S
  let : Nontrivial Z := S.isPGroup'.center_nontrivial
  have hzdiv := (S.isPGroup'.to_subgroup Z).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne'
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := Z) 2 hzdiv
  let w : G := ((z : S) : G)
  have hw : orderOf w = 2 := (Subgroup.orderOf_coe (z : S)).trans ((Subgroup.orderOf_coe z).trans hz)
  have hcomm (a : S) : (a : G) * w = w * (a : G) :=
    congrArg (fun q : S => (q : G)) (mem_center_iff.mp z.property a)
  have hfree (Q : X) : w • Q ≠ Q := by
    intro hfix
    have h4 := (involution_fixed hc hns hw).resolve_left
      (Nat.card_pos_iff.mpr ⟨⟨⟨Q,hfix⟩⟩, inferInstance⟩).ne'
    have hsub : orbit S.toSubgroup Q ⊆ fixedBy X w := by
      rintro _ ⟨a,rfl⟩
      change w • ((a : G) • Q) = (a : G) • Q
      rw [← mul_smul, ← hcomm, mul_smul, hfix]
    have hle := Set.ncard_le_ncard hsub
    change Nat.card (orbit S.toSubgroup Q) ≤ Nat.card (fixedBy X w) at hle
    rw [show Nat.card (fixedBy X w) = 4 from h4] at hle
    let D := stabilizer S.toSubgroup Q
    let j : D →* stabilizer G Q :=
      { toFun a := ⟨a.val.val,a.property⟩
        map_one' := rfl
        map_mul' _ _ := rfl }
    have hj : Function.Injective j := fun a b h => Subtype.ext (Subtype.ext (congrArg (fun a : stabilizer G Q => (a : G)) h))
    have hd := Subgroup.card_dvd_of_injective j hj
    rw [(sylow_data hc hns Q).2.2] at hd
    have hD := D.card_subgroup_dvd_card
    rw [hs32] at hD
    have hbound := Nat.le_of_dvd (by decide : 0 < 2) (Nat.dvd_gcd hD hd)
    have hmul := D.card_mul_index
    change Nat.card D * (stabilizer S.toSubgroup Q).index = Nat.card S at hmul
    rw [index_stabilizer, hs32] at hmul
    have hsmall := Nat.mul_le_mul hbound hle
    change Nat.card D * Nat.card (orbit S.toSubgroup Q) = 32 at hmul
    omega
  have hctw : Commute t w := hcomm ⟨t,hS (mem_zpowers t)⟩
  have hwt2 : (w*t) ^ 2 = 1 := by rw [hctw.symm.mul_pow, ht2, ← hw, pow_orderOf_eq_one, one_mul]
  have hprod : orderOf (w*t) = 2 := (Nat.dvd_prime Nat.prime_two).mp
    (orderOf_dvd_iff_pow_eq_one.mpr hwt2) |>.resolve_left (fun ho => by
      have he := congrArg (fun g : G => g • P) (orderOf_eq_one_iff.mp ho)
      exact hfree P (by simpa only [mul_smul, htP, one_smul] using he))
  exact ⟨t,w,ht,htP,hinv,ht4,hw,hfree,hctw,involution_fixed hc hns hprod⟩

end Erdos1160.Order24864
