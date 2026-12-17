module

public import Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.PrimeSylowNormalizerIncidence
import all Erdos1160.Order1040InvolutionCentralizers
import Erdos1160.External.Burnside.Burnside
import Mathlib.GroupTheory.Nilpotent

/-! # The Sylow seven count in a simple group of order 12096 -/

@[expose] public section

open Subgroup

namespace Erdos1160.SeedFourteen

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem simple_order12096_sylow_sevens (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 12096) (hns : ¬ Group.IsSolvable G) : Nat.card (Sylow 7 G) = 288 := by
  classical
  let : Fintype G := Fintype.ofFinite _
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 G := default
  have hh := actual_incidence_conditions 5 (by decide : 2 < 12096) hG
    (by decide : 12096 = 7 * 1728) (by decide) hns P
  have htest : ∀ r ∈ (1728 : ℕ).divisors, primeSylowIncidenceConditions 5 12096 7 r →
      r = 64 ∨ r = 288 := by decide +kernel
  refine (htest _ hh.2.2.1 hh.2.2.2).resolve_left ?_
  intro he
  let N := normalizer (P : Set G)
  have hN : Nat.card N = 189 := by rw [show Nat.card N = _ from hh.2.1, he]
  let T : Sylow 3 N := default
  have hT : Nat.card T = 27 := (sylow_card_index_of_card_eq_prime_pow_mul T
    (a := 3) (k := 7) hN (by decide)).1
  let : IsCyclic P := isCyclic_of_prime_card hh.1
  have ha : Nat.card (MulAut P) = 6 := by rw [IsCyclic.card_mulAut, hh.1]; decide
  let f := P.toSubgroup.normalizerMonoidHom.comp T.toSubgroup.subtype
  have hk : f.ker ≠ ⊥ := by
    intro hb
    have hle := Nat.card_le_card_of_injective f ((MonoidHom.ker_eq_bot_iff f).mp hb)
    rw [ha] at hle
    omega
  let : Group.IsNilpotent T := T.isPGroup'.isNilpotent
  let D := f.ker ⊓ center T
  have hd : D ≠ ⊥ := Group.IsNilpotent.inf_center_ne_bot_of_normal hk
  have h3 : 3 ∣ Nat.card D := (T.isPGroup'.to_subgroup D).card_eq_or_dvd.resolve_left
    (fun h => hd (D.eq_bot_of_card_eq h))
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := D) 3 h3
  let u : N := z.val.val
  let t : G := u.val
  have ht : orderOf t = 3 := (Subgroup.orderOf_coe u).trans
    ((Subgroup.orderOf_coe z.val).trans ((Subgroup.orderOf_coe z).trans hz))
  have hker : u ∈ P.toSubgroup.normalizerMonoidHom.ker := z.property.1
  have htC : t ∈ centralizer (P : Set G) := by
    rwa [Subgroup.normalizerMonoidHom_ker] at hker
  let C := centralizer ({t} : Set G)
  have hPC : P.toSubgroup ≤ C := (sylow_le_involution_centralizer_iff P t).mpr htC
  let i : T →* C :=
    { toFun := fun a => ⟨a.val.val, mem_centralizer_singleton_iff.mpr
        (congrArg (fun k : T => k.val.val) (Subgroup.mem_center_iff.mp z.property.2 a))⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hi : Function.Injective i := fun _ _ he =>
    Subtype.ext (Subtype.ext (congrArg (fun k : C => k.val) he))
  have h27 : 27 ∣ Nat.card C := hT ▸ Subgroup.card_dvd_of_injective i hi
  have h7 : 7 ∣ Nat.card C := hh.1 ▸ card_dvd_of_le hPC
  have ht1 : t ≠ 1 := by intro he; rw [he, orderOf_one] at ht; contradiction
  have h189 := (by decide : Nat.Coprime 27 7).mul_dvd_of_dvd_of_dvd h27 h7
  obtain ⟨u, hu⟩ := h189
  let m := Nat.card (ConjClasses.mk t).carrier
  have he : m * Nat.card C = 12096 := (ConjClasses.nat_card_carrier_mul_card_centralizer t).trans hG
  have hm : m ∣ 2 ^ 6 := by
    refine ⟨u, ?_⟩
    rw [hu] at he
    change m * (189 * u) = 12096 at he
    rw [mul_left_comm m 189 u] at he
    omega
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hm
  have hna : ¬ IsMulCommutative G := fun hc => hns (Group.isSolvable_of_comm hc.is_comm.comm)
  exact not_isSimpleGroup_of_conjClasses_card_eq_prime_pow hna Nat.prime_two ht1 hk

end Erdos1160.SeedFourteen

/-- info: 'Erdos1160.SeedFourteen.simple_order12096_sylow_sevens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFourteen.simple_order12096_sylow_sevens
