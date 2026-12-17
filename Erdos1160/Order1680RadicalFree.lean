module

public import Erdos1160.Order1680RadicalDivisors
public import Erdos1160.Order1680Simple
public import Erdos1160.SolvableRadical

import Erdos1160.CoprimeSylowAutomorphismProduct
import Erdos1160.FifteenRadicalFree
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.RadicalFreeSocle
import Erdos1160.SelfCentralizingOddHall
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-!
# The radical-free terminal orders dividing 1680

A normal subgroup of a radical-free group is radical-free. At full
order 1680 its possible proper orders are incompatible with the
Sylow seven count, or force an impossible conjugation embedding.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem order1680_solvableRadical_characteristic {G : Type*} [Group G] [Finite G] :
    (solvableRadical G).Characteristic := by
  apply Subgroup.characteristic_iff_le_comap.mpr
  intro e x hx
  let R := solvableRadical G
  let T := R.map e.toMonoidHom
  let : T.Normal := (inferInstance : R.Normal).map _ e.surjective
  let : Group.IsSolvable T := Group.isSolvable_of_surjective (e.toMonoidHom.subgroupMap_surjective R)
  exact le_solvableRadical T ⟨x, hx, rfl⟩

private theorem order1680_no_solvable_normal_subgroup {G : Type*} [Group G] [Finite G]
    (hR : solvableRadical G = ⊥) (N : Subgroup G) (hN : N.Normal) (hs : Group.IsSolvable N) :
    N = ⊥ := by
  let : N.Normal := hN
  let : Group.IsSolvable N := hs
  exact le_bot_iff.mp (hR ▸ le_solvableRadical N)

private theorem order1680_normal_solvableRadical_eq_bot {G : Type*} [Group G] [Finite G]
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (N : Subgroup G) [N.Normal] : solvableRadical N = ⊥ := by
  let R := solvableRadical N
  let : R.Characteristic := order1680_solvableRadical_characteristic
  let : Group.IsSolvable (R.map N.subtype) := Group.isSolvable_of_surjective (N.subtype.subgroupMap_surjective R)
  exact (Subgroup.map_eq_bot_iff_of_injective R N.subtype_injective).mp
    (hrad (R.map N.subtype) inferInstance inferInstance)

private theorem false_of_order1680_normal_sixty (G : FiniteGrp.{0}) (hG : Nat.card G = 1680)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (N : Subgroup G) [N.Normal] (hN : Nat.card N = 60) : False := by
  let C := centralizer (N : Set G)
  have hcenter := center_eq_bot_of_normal_of_radical_free hrad N
  let f := (QuotientGroup.mk' N).comp C.subtype
  have hf : Function.Injective f := by
    apply f.ker_eq_bot_iff.mp
    apply le_bot_iff.mp
    intro x hx
    have hπ : QuotientGroup.mk' N (x : G) = 1 := MonoidHom.mem_ker.mp hx
    have hxN : (x : G) ∈ N := (QuotientGroup.eq_one_iff (x : G)).mp hπ
    let y : N := ⟨x, hxN⟩
    have hy : y ∈ center N := by
      rw [Subgroup.mem_center_iff]
      intro z
      apply Subtype.ext
      exact Subgroup.mem_centralizer_iff.mp x.property (z : G) z.property
    have hy1 : y = 1 := Subgroup.mem_bot.mp (hcenter ▸ hy)
    exact Subgroup.mem_bot.mpr (Subtype.ext (congrArg (fun z : N => (z : G)) hy1))
  have hQ : Nat.card (G ⧸ N) = 28 := by
    have hprod := N.card_mul_index
    rw [N.index_eq_card, hN, hG] at hprod
    omega
  let : Group.IsSolvable (G ⧸ N) :=
    isSolvable_of_primeFactors_card_le_two (FiniteGrp.of (G ⧸ N)) (by
      change (Nat.card (G ⧸ N)).primeFactors.card ≤ 2
      rw [hQ]
      decide +kernel)
  have hC : C = ⊥ := hrad C inferInstance (Group.isSolvable_of_isSolvable_injective hf)
  let c := MulAut.conjNormal (H := N)
  have hc : Function.Injective c := by
    apply c.ker_eq_bot_iff.mp
    rw [conjNormal_ker_eq_centralizer]
    exact hC
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N)) DFunLike.coe_injective
  let S : Sylow 7 (MulAut N) := default
  have hcap : Nat.card S ≤ 1 := by
    apply (card_sylow_mulAut_le_prod_linear_of_not_dvd_card (by rw [hN]; decide) S).trans
    rw [hN]
    decide +kernel
  have h7 : 7 ∣ Nat.card (MulAut N) :=
    (show 7 ∣ 1680 by decide).trans (hG ▸ Subgroup.card_dvd_of_injective c hc)
  exact (by decide : ¬ 7 ≤ 1) ((Nat.le_of_dvd Nat.card_pos (S.dvd_card_of_dvd_card h7)).trans hcap)

private theorem false_of_order1680_normal_one_twenty (G : FiniteGrp.{0}) (hG : Nat.card G = 1680)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (N : Subgroup G) [N.Normal] (hN : Nat.card N = 120) : False := by
  have hns : ¬ Group.IsSolvable N := by
    intro h
    have hbot := hrad N inferInstance h
    rw [hbot, Subgroup.card_bot] at hN
    omega
  have hNrad := order1680_no_solvable_normal_subgroup (order1680_normal_solvableRadical_eq_bot hrad N)
  rcases nonempty_mulEquiv_alternating_or_symmetric_five_of_card_two_pow_mul_fifteen
      (a := 3) hN hns hNrad with he | he
  · have h := Nat.card_congr (Classical.choice he).toEquiv
    rw [hN, nat_card_alternatingGroup, Nat.card_fin] at h
    norm_num at h
  · let e := Classical.choice he
    let D := commutator N
    let : D.Characteristic := by
      change (commutator N).Characteristic
      rw [commutator_def]
      infer_instance
    let K := D.map N.subtype
    have hmap : D.map e.toMonoidHom = alternatingGroup (Fin 5) :=
      (map_commutator_of_surjective e.surjective).trans
        (alternatingGroup.commutator_perm_eq (by simp))
    have hK : Nat.card K = 60 := by
      rw [show Nat.card K = Nat.card D from Subgroup.card_subtype N D,
        ← Subgroup.card_map_of_injective (K := D) (f := e.toMonoidHom) e.injective, hmap, nat_card_alternatingGroup, Nat.card_fin]
      decide
    exact false_of_order1680_normal_sixty G hG hrad K hK

private theorem order1680_sylow_seven_le_of_normal_of_seven_dvd {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 7)] (hG : Nat.card G = 1680) (N : Subgroup G) [N.Normal]
    (h7 : 7 ∣ Nat.card N) (P : Sylow 7 G) : (P : Subgroup G) ≤ N := by
  have hQ : ¬ 7 ∣ Nat.card (G ⧸ N) := by
    intro h
    have hm := N.card_mul_index
    rw [N.index_eq_card, hG] at hm
    exact (by decide : ¬ 7 * 7 ∣ 1680) (hm ▸ Nat.mul_dvd_mul h7 h)
  let f := QuotientGroup.mk' N
  let R := (P : Subgroup G).map f
  have hP : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 240) hG (by decide)).1
  have hR : Nat.card R = 1 :=
    Nat.eq_one_of_dvd_coprimes (Nat.prime_seven.coprime_iff_not_dvd.mpr hQ)
      (hP ▸ (P : Subgroup G).card_map_dvd f) R.card_subgroup_dvd_card
  have hle : (P : Subgroup G) ≤ f.ker :=
    (Subgroup.map_eq_bot_iff (H := (P : Subgroup G))).mp (R.eq_bot_of_card_eq hR)
  change (P : Subgroup G) ≤ (QuotientGroup.mk' N).ker at hle
  rwa [QuotientGroup.ker_mk'] at hle

private theorem false_of_order1680_normal_seven_dvd {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 7)] (hG : Nat.card G = 1680) (hS : Nat.card (Sylow 7 G) = 120)
    (N : Subgroup G) [N.Normal] (h7 : 7 ∣ Nat.card N) (hN : Nat.card N ≤ 336) : False := by
  have hle (P : Sylow 7 G) : (P : Subgroup G) ≤ N := order1680_sylow_seven_le_of_normal_of_seven_dvd hG N h7 P
  let P : Sylow 7 G := default
  let Q := P.subtype (hle P)
  have hP : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 240) hG (by decide)).1
  have hQ : Nat.card Q = 7 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe (hle P)).toEquiv).trans hP
  have hlow : 120 ≤ Nat.card (Sylow 7 N) := by
    rw [← hS]
    exact Nat.card_le_card_of_injective (fun T : Sylow 7 G => T.subtype (hle T))
      (fun _ _ => Sylow.subtype_injective)
  have hindex := Nat.le_of_dvd (Nat.pos_of_ne_zero (Q : Subgroup N).index_ne_zero_of_finite)
    Q.card_dvd_index
  have hprod := Q.card_mul_index
  rw [hQ] at hprod
  omega

private theorem false_of_order1680_radical_free (G : FiniteGrp.{0}) [Fact (Nat.Prime 7)]
    (hG : Nat.card G = 1680) (hS : Nat.card (Sylow 7 G) = 120)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) : False := by
  have htop : (⊤ : Subgroup G) ≠ ⊥ := by
    intro h
    have he := congrArg (fun N : Subgroup G => Nat.card N) h
    rw [Subgroup.card_top, Subgroup.card_bot, hG] at he
    omega
  have hns : ¬ Group.IsSolvable G := fun h => by
    let : Group.IsSolvable G := h
    exact htop (hrad ⊤ inferInstance inferInstance)
  let : Nontrivial G := (subsingleton_or_nontrivial G).resolve_left fun hs => by
    let : Subsingleton G := hs
    exact hns inferInstance
  let : IsSimpleGroup G := by
    constructor
    intro N hN
    by_cases hb : N = ⊥
    · exact Or.inl hb
    · right
      let : N.Normal := hN
      have hd : Nat.card N ∣ 1680 := hG ▸ N.card_subgroup_dvd_card
      have hp : 1 < Nat.card N := N.one_lt_card_iff_ne_bot.mpr hb
      have hNr := order1680_no_solvable_normal_subgroup (order1680_normal_solvableRadical_eq_bot hrad N)
      have hcases := order1680_radical_free_divisor_cases (FiniteGrp.of N) hd hp hNr
      rcases hcases with h | h | h | h | ⟨h, _⟩
      · exact (false_of_order1680_normal_sixty G hG hrad N h).elim
      · exact (false_of_order1680_normal_one_twenty G hG hrad N h).elim
      · exact (false_of_order1680_normal_seven_dvd hG hS N (h ▸ (by decide : 7 ∣ 168))
          (h ▸ (by decide : 168 ≤ 336))).elim
      · exact (false_of_order1680_normal_seven_dvd hG hS N (h ▸ (by decide : 7 ∣ 336))
          (h ▸ (by decide : 336 ≤ 336))).elim
      · exact N.eq_top_of_card_eq (h.trans hG.symm)
  exact false_of_order1680_simple_of_sylow_seven_count hG hns hS

/-- The nontrivial radical-free quotients of groups of order 1680 have
orders sixty, one hundred twenty, one hundred sixty-eight, or three
hundred thirty-six. -/
theorem order1680_radical_free_terminal_orders (G : FiniteGrp.{0})
    (hd : Nat.card G ∣ 1680) (hp : 1 < Nat.card G) (hR : solvableRadical G = ⊥) :
    Nat.card G ∈ ({60, 120, 168, 336} : Finset ℕ) := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hrad := order1680_no_solvable_normal_subgroup hR
  rcases order1680_radical_free_divisor_cases G hd hp hrad with h | h | h | h | ⟨hG, hS⟩
  · simp [h]
  · simp [h]
  · simp [h]
  · simp [h]
  · exact (false_of_order1680_radical_free G hG hS hrad).elim

end Erdos1160

/--
info: 'Erdos1160.order1680_radical_free_terminal_orders' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1680_radical_free_terminal_orders
