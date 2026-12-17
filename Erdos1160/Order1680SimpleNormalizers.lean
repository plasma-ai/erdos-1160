module

public import Erdos1160.Order1260SimpleDivisors
public import Erdos1160.OrderThirty

import all Erdos1160.Order1260SimpleDivisors
import Erdos1160.SimpleAbelianSylowTransfer
import Mathlib.Data.Finite.Perm
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Prime Sylow normalizers at simple order 1680

Transfer bounds the centralizers of prime Sylow subgroups. Only two
Sylow five counts survive the first action test. At count fifty-six,
the characteristic Sylow five subgroup of an order-thirty centralizer
contradicts the order of its normalizer.
-/

@[expose] public section

open Equiv Subgroup
open scoped IsMulCommutative

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

/-- The order of a Sylow normalizer times the number of Sylow subgroups
is the order of the full group. -/
theorem order1680_sylow_normalizer_card_mul_count {p : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hG : Nat.card G = 1680) :
    Nat.card (normalizer (P : Set G)) * Nat.card (Sylow p G) = 1680 := by
  rw [P.card_eq_index_normalizer, Subgroup.card_mul_index, hG]

variable [IsSimpleGroup G]

/-- A prime Sylow subgroup of a nonsolvable simple group has nontrivial
normalizer action, of order dividing the cyclic automorphism group order. -/
theorem order1680_prime_sylow_centralizer_arithmetic {p : ℕ} [Fact p.Prime]
    (hns : ¬ Group.IsSolvable G) (P : Sylow p G) (hP : Nat.card P = p) :
    Nat.card (centralizer (P : Set G)) * Nat.card (P : Subgroup G).normalizerMonoidHom.range =
        Nat.card (normalizer (P : Set G)) ∧
      Nat.card (P : Subgroup G).normalizerMonoidHom.range ∣ p - 1 ∧
      1 < Nat.card (P : Subgroup G).normalizerMonoidHom.range := by
  let : IsCyclic P := isCyclic_of_prime_card hP
  let : Finite (MulAut P) :=
    Finite.of_injective (fun a : MulAut P => (a : P → P)) DFunLike.coe_injective
  let f := (P : Subgroup G).normalizerMonoidHom
  have haut : Nat.card (MulAut P) = p - 1 := by
    rw [IsCyclic.card_mulAut, hP, Nat.totient_prime (Fact.out : p.Prime)]
  have hker : Nat.card f.ker = Nat.card (centralizer (P : Set G)) := by
    rw [show f.ker = _ from Subgroup.normalizerMonoidHom_ker (P : Subgroup G)]
    exact Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (P : Set G))).toEquiv
  refine ⟨hker ▸ Subgroup.card_ker_mul_card_range f, haut ▸ f.range.card_subgroup_dvd_card, ?_⟩
  change 1 < Nat.card f.range
  by_contra! hle
  have hbot : f.range = ⊥ := f.range.eq_bot_of_card_eq (le_antisymm hle Nat.card_pos)
  let M := normalizer (P : Set G)
  have hcentral : M ≤ centralizer (P : Set G) := by
    intro a ha
    let x : M := ⟨a, ha⟩
    have hx : f x ∈ f.range := ⟨x, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hx
    have hk : x ∈ f.ker := MonoidHom.mem_ker.mpr hx
    change x ∈ (P : Subgroup G).normalizerMonoidHom.ker at hk
    rw [Subgroup.normalizerMonoidHom_ker] at hk
    exact hk
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := P) p (hP.symm ▸ dvd_rfl)
  have hxc : (x : G) ∈ centralizer (M : Set G) := by
    intro a ha
    exact (Subgroup.mem_centralizer_iff.mp (hcentral ha) x x.property).symm
  have hx1 := eq_one_of_centralizes_abelian_sylow_normalizer P
    (sylow_ne_top_of_not_solvable hns P) x.property hxc
  have hxone : x = 1 := Subtype.ext hx1
  exact (Fact.out : p.Prime).ne_one (hx.symm.trans (hxone ▸ orderOf_one))

/-- With 120 Sylow seven subgroups at order 1680, every Sylow seven
normalizer has order fourteen and centralizer of order seven. -/
theorem order1680_sylow_seven_centralizer [Fact (Nat.Prime 7)] (hG : Nat.card G = 1680)
    (hns : ¬ Group.IsSolvable G) (h7 : Nat.card (Sylow 7 G) = 120) (P : Sylow 7 G) :
    Nat.card (normalizer (P : Set G)) = 14 ∧ Nat.card (centralizer (P : Set G)) = 7 := by
  have hP : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 240) hG (by decide)).1
  have hm := order1680_sylow_normalizer_card_mul_count P hG
  rw [h7] at hm
  have hM : Nat.card (normalizer (P : Set G)) = 14 := by omega
  obtain ⟨hprod, hd, hlt⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
  rw [hM] at hprod
  have hd14 : Nat.card (P : Subgroup G).normalizerMonoidHom.range ∣ 14 :=
    hprod ▸ dvd_mul_left _ _
  have hd2 : Nat.card (P : Subgroup G).normalizerMonoidHom.range ∣ 2 := Nat.dvd_gcd hd hd14
  have htwo := ((Nat.dvd_prime Nat.prime_two).mp hd2).resolve_left (by omega : _ ≠ 1)
  rw [htwo] at hprod
  exact ⟨hM, by omega⟩

/-- A simple group of order 1680 has 21 or 56 Sylow five subgroups. -/
theorem order1680_simple_sylow_five_cases [Fact (Nat.Prime 5)] (hG : Nat.card G = 1680)
    (hns : ¬ Group.IsSolvable G) : Nat.card (Sylow 5 G) = 21 ∨ Nat.card (Sylow 5 G) = 56 := by
  let P : Sylow 5 G := default
  have hp (Q : Sylow 5 G) : Nat.card Q = 5 ∧ Q.index = 336 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 336) hG (by decide)
  have hd : Nat.card (Sylow 5 G) ∣ 336 := (hp P).2 ▸ P.card_dvd_index
  have htest : ∀ d ∈ (336 : ℕ).divisors, d ≡ 1 [MOD 5] →
      d = 1 ∨ d = 6 ∨ d = 16 ∨ d = 21 ∨ d = 56 ∨ d = 336 := by decide +kernel
  have hcases := htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 5 G)
  have hm := order1680_sylow_normalizer_card_mul_count P hG
  rcases hcases with h | h | h | h | h | h
  · exact (false_of_unique_prime_sylow hns P (hp P).1 h).elim
  · let f := MulAction.toPermHom G (Sylow 5 G)
    have hf : Function.Injective f := simple_sylow_action_injective (fun Q => (hp Q).1) (by rw [h]; decide)
    have hdiv := Subgroup.card_dvd_of_injective f hf
    rw [Nat.card_perm, h, hG] at hdiv
    exact ((by decide : ¬ 1680 ∣ (6 : ℕ).factorial) hdiv).elim
  · rw [h] at hm
    have hM : Nat.card (normalizer (P : Set G)) = 105 := by omega
    exact (false_of_coprime_prime_sylow_normalizer hns P (hp P).1 (by rw [hM]; decide)).elim
  · exact Or.inl h
  · exact Or.inr h
  · rw [h] at hm
    have hM : Nat.card (normalizer (P : Set G)) = 5 := by omega
    exact (false_of_coprime_prime_sylow_normalizer hns P (hp P).1 (by rw [hM]; decide)).elim

/-- A Sylow three normalizer has order prime to seven when the Sylow seven
centralizers have order seven. -/
theorem order1680_seven_not_dvd_sylow_three_normalizer [Fact (Nat.Prime 3)] [Fact (Nat.Prime 7)]
    (hG : Nat.card G = 1680) (hns : ¬ Group.IsSolvable G)
    (h7 : Nat.card (Sylow 7 G) = 120) (Q : Sylow 3 G) :
    ¬ 7 ∣ Nat.card (normalizer (Q : Set G)) := by
  classical
  intro h
  let N := normalizer (Q : Set G)
  have hQ : Nat.card Q = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 560) hG (by decide)).1
  let : IsCyclic Q := isCyclic_of_prime_card hQ
  let : Finite (MulAut Q) := Finite.of_injective (fun a : MulAut Q => (a : Q → Q)) DFunLike.coe_injective
  let f := (Q : Subgroup G).normalizerMonoidHom
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := N) 7 h
  have haut : Nat.card (MulAut Q) = 2 := by rw [IsCyclic.card_mulAut, hQ]; decide
  have h7d : orderOf (f x) ∣ 7 := hx ▸ orderOf_map_dvd f x
  have h2d : orderOf (f x) ∣ 2 := haut ▸ orderOf_dvd_natCard (f x)
  have hxk : x ∈ f.ker := MonoidHom.mem_ker.mpr
    (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide) h7d h2d))
  change x ∈ (Q : Subgroup G).normalizerMonoidHom.ker at hxk
  rw [Subgroup.normalizerMonoidHom_ker] at hxk
  let C := zpowers (x : G)
  have hC : Nat.card C = 7 := by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx]
  let P : Sylow 7 G := Sylow.ofCard C (by rw [hC, hG]; decide +kernel)
  have hCQ : C ≤ centralizer (Q : Set G) := zpowers_le.mpr hxk
  have hQC : (Q : Subgroup G) ≤ centralizer (P : Set G) := Subgroup.le_centralizer_iff.mp hCQ
  have hCd : 3 ∣ Nat.card (centralizer (P : Set G)) := hQ ▸ Subgroup.card_dvd_of_le hQC
  rw [(order1680_sylow_seven_centralizer hG hns h7 P).2] at hCd
  exact (by decide : ¬ 3 ∣ 7) hCd

private theorem false_of_simple_order1680_seven_sylow_three [Fact (Nat.Prime 3)]
    (hG : Nat.card G = 1680) (h3 : Nat.card (Sylow 3 G) = 7) : False := by
  let u := MulAction.toPermHom G (Sylow 3 G)
  let e : Sylow 3 G ≃ Fin 7 := (Finite.equivFin _).trans (finCongr h3)
  let f := e.permCongrHom.toMonoidHom.comp u
  have hp (Q : Sylow 3 G) : Nat.card Q = 3 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 560) hG (by decide)).1
  have hf : Function.Injective f := e.permCongrHom.injective.comp
    (simple_sylow_action_injective hp (by rw [h3]; decide))
  let v := f.codRestrict (alternatingGroup (Fin 7)) (fun x =>
    Perm.mem_alternatingGroup.mpr (sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide) f x))
  have hv : Function.Injective v := fun x y h => hf (congrArg Subtype.val h)
  have hd := Subgroup.card_dvd_of_injective v hv
  rw [hG, nat_card_alternatingGroup, Nat.card_fin] at hd
  exact (by decide : ¬ 1680 ∣ (7 : ℕ).factorial / 2) hd

/-- Order 1680 with 120 Sylow seven subgroups excludes the Sylow five
count fifty-six in the simple case. -/
theorem false_of_order1680_fifty_six_sylow_five [Fact (Nat.Prime 3)]
    [Fact (Nat.Prime 5)] [Fact (Nat.Prime 7)] (hG : Nat.card G = 1680)
    (hns : ¬ Group.IsSolvable G) (h7 : Nat.card (Sylow 7 G) = 120)
    (h5 : Nat.card (Sylow 5 G) = 56) : False := by
  classical
  let P : Sylow 5 G := default
  have hp (R : Sylow 5 G) : Nat.card R = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 336) hG (by decide)).1
  have hM5 (R : Sylow 5 G) : Nat.card (normalizer (R : Set G)) = 30 := by
    have h := order1680_sylow_normalizer_card_mul_count R hG
    rw [h5] at h
    omega
  obtain ⟨hmul5, hd4, hlt5⟩ := order1680_prime_sylow_centralizer_arithmetic hns P (hp P)
  rw [hM5] at hmul5
  have hd30 : Nat.card (P : Subgroup G).normalizerMonoidHom.range ∣ 30 := hmul5 ▸ dvd_mul_left _ _
  have hd2 : Nat.card (P : Subgroup G).normalizerMonoidHom.range ∣ 2 := Nat.dvd_gcd hd4 hd30
  have htwo := ((Nat.dvd_prime Nat.prime_two).mp hd2).resolve_left (by omega : _ ≠ 1)
  rw [htwo] at hmul5
  have hC5 : Nat.card (centralizer (P : Set G)) = 15 := by omega
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := centralizer (P : Set G)) 3
    (by rw [hC5]; decide)
  let D := zpowers (x : G)
  have hD : Nat.card D = 3 := by rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx]
  let Q : Sylow 3 G := Sylow.ofCard D (by rw [hD, hG]; decide +kernel)
  let M := normalizer (Q : Set G)
  have hP3 : (P : Subgroup G) ≤ M :=
    (Subgroup.le_centralizer_iff.mp (show D ≤ centralizer (P : Set G) from zpowers_le.mpr x.property)).trans
      (Subgroup.centralizer_le_normalizer (Q : Set G))
  have h5M : 5 ∣ Nat.card M := hp P ▸ Subgroup.card_dvd_of_le hP3
  have h3M : 3 ∣ Nat.card M := hD ▸ Subgroup.card_dvd_of_le
    (show (Q : Subgroup G) ≤ M from Subgroup.le_normalizer)
  have h7M : ¬ 7 ∣ Nat.card M := order1680_seven_not_dvd_sylow_three_normalizer hG hns h7 Q
  have hidx : Nat.card (Sylow 3 G) = 1680 / Nat.card M := by
    rw [Q.card_eq_index_normalizer, Subgroup.index_eq_card_div, hG]
  have hcong := card_sylow_modEq_one 3 G
  rw [hidx] at hcong
  have htest : ∀ d ∈ (1680 : ℕ).divisors, 3 ∣ d → 5 ∣ d → ¬ 7 ∣ d →
      1680 / d ≡ 1 [MOD 3] → d = 15 ∨ d = 60 ∨ d = 240 := by decide +kernel
  have hcases := htest _ (Nat.mem_divisors.mpr ⟨hG ▸ M.card_subgroup_dvd_card, by decide⟩)
    h3M h5M h7M hcong
  rcases hcases with hM | hM | hM
  · exact false_of_coprime_prime_sylow_normalizer hns Q hD (by rw [hM]; decide)
  · let f := (Q : Subgroup G).normalizerMonoidHom
    let C := f.ker
    obtain ⟨hprod, hd, hlt⟩ := order1680_prime_sylow_centralizer_arithmetic hns Q hD
    have htwo := ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left (by omega : _ ≠ 1)
    have hc : Nat.card (centralizer (Q : Set G)) = 30 := by rw [htwo, hM] at hprod; omega
    have hC : Nat.card C = 30 := by
      change Nat.card (Q : Subgroup G).normalizerMonoidHom.ker = 30
      rw [Subgroup.normalizerMonoidHom_ker]
      exact (Nat.card_congr
        (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (Q : Set G))).toEquiv).trans hc
    obtain ⟨K, hK, hKcard⟩ := exists_normal_five_of_card_thirty hC
    let R : Sylow 5 C := Sylow.ofCard K (by rw [hKcard, hC]; decide +kernel)
    let : K.Characteristic := R.characteristic_of_normal hK
    let V := K.map C.subtype
    let : V.Normal := inferInstanceAs ((K.map C.subtype).Normal)
    let W := V.map M.subtype
    have hW : Nat.card W = 5 := (Subgroup.card_map_of_injective M.subtype_injective).trans
      ((Subgroup.card_map_of_injective C.subtype_injective).trans hKcard)
    have hWM : W ≤ M := Subgroup.map_subtype_le V
    have hMN : M ≤ normalizer (W : Set G) := by
      apply (Subgroup.normal_subgroupOf_iff_le_normalizer hWM).mp
      change ((V.map M.subtype).comap M.subtype).Normal
      rw [Subgroup.comap_map_eq_self_of_injective M.subtype_injective]
      infer_instance
    let T : Sylow 5 G := Sylow.ofCard W (by rw [hW, hG]; decide +kernel)
    have hd' := Subgroup.card_dvd_of_le hMN
    change Nat.card M ∣ Nat.card (normalizer (T : Set G)) at hd'
    rw [hM, hM5 T] at hd'
    exact (by decide : ¬ 60 ∣ 30) hd'
  · exact false_of_simple_order1680_seven_sylow_three hG (by rw [hidx, hM])

end Erdos1160

/-- info: 'Erdos1160.false_of_order1680_fifty_six_sylow_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.false_of_order1680_fifty_six_sylow_five
