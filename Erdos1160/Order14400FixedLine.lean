module

public import Erdos1160.Order14400SharedElements
import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

open Subgroup MulAction
open scoped Pointwise

namespace Erdos1160.SeedFourteen

local instance order14400FixedPrime : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
local instance order14400FixedThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem order14400_sixteen_of_ninety_six {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (hG : Nat.card G = 14400) (hns : ¬Group.IsSolvable G) (P : Sylow 5 G)
    (hr : Nat.card (Sylow 5 G) = 96) :
    ∃ Q : Sylow 5 G, P ≠ Q ∧ Nat.card (P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) = 5 ∧
      (normalizer ((P.toSubgroup ⊓ Q.toSubgroup : Subgroup G) : Set G)).index = 16 := by
  classical
  let M := normalizer (P : Set G)
  let : MulDistribMulAction M P := MulDistribMulAction.compHom P P.toSubgroup.normalizerMonoidHom
  let X : SubMulAction M P := {
    carrier := SharedFiveElements P
    smul_mem' := by
      intro g z hz
      obtain ⟨hne,Q,hQP,hzQ⟩ := hz
      have hgP : (g : G) • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr g.property
      exact ⟨fun he => hne ((P.toSubgroup.normalizerMonoidHom g).injective (he.trans (map_one _).symm)),
        (g : G) • Q,fun he => hQP (MulAction.injective g.val (he.trans hgP.symm)),Subgroup.mem_map.mpr ⟨z.val,hzQ,rfl⟩⟩ }
  have h96 := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer,hr,hG] at h96
  have hM : Nat.card M = 150 := by change Nat.card (normalizer (P : Set G)) = 150; omega
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G := M) 3 (by rw [hM]; decide)
  let := Fintype.ofFinite X
  let f := MulAction.toPermHom M X
  have hpow : (f u) ^ 3 ^ 1 = 1 := by rw [pow_one,← map_pow,← hu,pow_orderOf_eq_one,map_one]
  have h16 : Fintype.card X = 16 := Fintype.card_eq_nat_card.trans (card_shared_five_elements_eq_sixteen hG hns P hr)
  obtain ⟨w,hw⟩ := Equiv.Perm.exists_fixed_point_of_prime (by rw [h16]; decide : ¬3 ∣ Fintype.card X) hpow
  obtain ⟨hne,Q,hQP,hQ⟩ := w.property
  obtain ⟨he,h5⟩ := shared_five_generator hG P w.val hne Q hQP hQ
  let L := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (L : Set G)
  have hcentral : (u : G) ∈ centralizer ({(w.val : G)} : Set G) := by
    apply mem_centralizer_singleton_iff.mpr
    have hconj := congrArg (fun a : X => (a.val : G)) hw
    change (u : G) * (w.val : G) * (u : G)⁻¹ = (w.val : G) at hconj
    exact mul_inv_eq_iff_eq_mul.mp hconj
  have huH : (u : G) ∈ H := by
    apply centralizer_le_normalizer
    change zpowers (w.val : G) = L at he
    rw [← he,zpowers_eq_closure,centralizer_closure]
    exact hcentral
  have hP : Nat.card P = 25 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 576) hG (by decide)).1
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) hP
  have hPH : P.toSubgroup ≤ H := (le_centralizer_iff.mp ((show L ≤ P.toSubgroup from inf_le_left).trans P.le_centralizer)).trans (centralizer_le_normalizer _)
  let A := P.subtype hPH
  let K := normalizer (A : Set H)
  have huK : (⟨u.val,huH⟩ : H) ∈ K := by
    change _ ∈ normalizer (P.toSubgroup.subgroupOf H : Set H)
    rw [← subgroupOf_normalizer_eq hPH]
    exact u.property
  have hd3 := K.orderOf_dvd_natCard huK
  have hout : orderOf (⟨u.val,huH⟩ : H) = 3 := (Subgroup.orderOf_coe _).symm.trans ((Subgroup.orderOf_coe u).trans hu)
  rw [hout] at hd3
  obtain ⟨_,hb,hd⟩ := order14400_pair_data hG hns P Q hQP.symm h5
  refine ⟨Q,hQP.symm,h5,?_⟩
  rcases hd with hd | hd | hd
  · omega
  · exact hd.1
  have hc := H.card_mul_index
  change H.index = 48 ∧ _ at hd
  rw [hd.1,hG] at hc
  have hk := K.card_mul_index
  change Nat.card K * (normalizer (A : Set H)).index = Nat.card H at hk
  rw [← A.card_eq_index_normalizer,hb] at hk
  omega

end Erdos1160.SeedFourteen
