module

public import Erdos1160.Order3360Simple
public import Erdos1160.SolvableRadical
import all Erdos1160.Order1680RadicalFree
import all Erdos1160.Order1680RadicalDivisors
import Erdos1160.OrderOneThousandOneHundredTwenty
import Erdos1160.CoprimeSylowAutomorphismProduct
import Erdos1160.FifteenRadicalFree
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.FourSylowThree
import Erdos1160.RadicalFreeSocle
import Erdos1160.SelfCentralizingOddHall
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-! # Radical-free groups at order 3360 -/

@[expose] public section

open Subgroup

namespace Erdos1160

private theorem false_of_order3360_normal_sixty (G : FiniteGrp.{0}) (hG : Nat.card G = 3360)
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
  have hQ : Nat.card (G ⧸ N) = 56 := by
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
    (show 7 ∣ 3360 by decide).trans (hG ▸ Subgroup.card_dvd_of_injective c hc)
  exact (by decide : ¬ 7 ≤ 1) ((Nat.le_of_dvd Nat.card_pos (S.dvd_card_of_dvd_card h7)).trans hcap)

private theorem false_of_order3360_normal_one_twenty (G : FiniteGrp.{0}) (hG : Nat.card G = 3360)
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
    exact false_of_order3360_normal_sixty G hG hrad K hK

private theorem order3360_sylow_seven_le_of_normal_of_seven_dvd {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 7)] (hG : Nat.card G = 3360) (N : Subgroup G) [N.Normal]
    (h7 : 7 ∣ Nat.card N) (P : Sylow 7 G) : (P : Subgroup G) ≤ N := by
  have hQ : ¬ 7 ∣ Nat.card (G ⧸ N) := by
    intro h
    have hm := N.card_mul_index
    rw [N.index_eq_card, hG] at hm
    exact (by decide : ¬ 7 * 7 ∣ 3360) (hm ▸ Nat.mul_dvd_mul h7 h)
  let f := QuotientGroup.mk' N
  let R := (P : Subgroup G).map f
  have hP : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 480) hG (by decide)).1
  have hR : Nat.card R = 1 :=
    Nat.eq_one_of_dvd_coprimes (Nat.prime_seven.coprime_iff_not_dvd.mpr hQ)
      (hP ▸ (P : Subgroup G).card_map_dvd f) R.card_subgroup_dvd_card
  have hle : (P : Subgroup G) ≤ f.ker :=
    (Subgroup.map_eq_bot_iff (H := (P : Subgroup G))).mp (R.eq_bot_of_card_eq hR)
  change (P : Subgroup G) ≤ (QuotientGroup.mk' N).ker at hle
  rwa [QuotientGroup.ker_mk'] at hle

private theorem false_of_order3360_normal_seven_dvd {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 7)] (hG : Nat.card G = 3360) (hS : Nat.card (Sylow 7 G) = 120)
    (N : Subgroup G) [N.Normal] (h7 : 7 ∣ Nat.card N) (hN : Nat.card N ≤ 672) : False := by
  have hle (P : Sylow 7 G) : (P : Subgroup G) ≤ N := order3360_sylow_seven_le_of_normal_of_seven_dvd hG N h7 P
  let P : Sylow 7 G := default
  let Q := P.subtype (hle P)
  have hP : Nat.card P = 7 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 480) hG (by decide)).1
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

private theorem order3360_card_eq_sixty_or_one_twenty_of_dvd_480 (G : FiniteGrp.{0})
    (hdiv : Nat.card G ∣ 480) (hpos : 1 < Nat.card G)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    Nat.card G = 60 ∨ Nat.card G = 120 := by
  have hns : ¬ Group.IsSolvable G := by
    intro hs
    let : Group.IsSolvable G := hs
    have ht := hrad (⊤ : Subgroup G) inferInstance inferInstance
    have he := congrArg (fun N : Subgroup G => Nat.card N) ht
    rw [Subgroup.card_top, Subgroup.card_bot] at he
    exact hpos.ne' he
  have hcases : ∀ n ∈ (480 : ℕ).divisors,
      n.primeFactors.card ≤ 2 ∨ ∃ a ∈ Finset.range 6, n = 2 ^ a * 15 := by
    decide +kernel
  rcases hcases _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) with hp | ⟨a, _, hcard⟩
  · exact (hns (isSolvable_of_primeFactors_card_le_two G hp)).elim
  · rcases nonempty_mulEquiv_alternating_or_symmetric_five_of_card_two_pow_mul_fifteen
      hcard hns hrad with e | e
    · left
      rw [Nat.card_congr (Classical.choice e).toEquiv, nat_card_alternatingGroup, Nat.card_fin]
      decide
    · right
      rw [Nat.card_congr (Classical.choice e).toEquiv, Nat.card_perm, Nat.card_fin]
      decide

private theorem order3360_seven_dvd_of_normal_ne_bot (G : FiniteGrp.{0}) (hG : Nat.card G = 3360)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (N : Subgroup G) [N.Normal] (hne : N ≠ ⊥) : 7 ∣ Nat.card N := by
  by_contra h
  have hdiv : Nat.card N ∣ 3360 := hG ▸ N.card_subgroup_dvd_card
  have htest : ∀ d ∈ (3360 : ℕ).divisors, ¬ 7 ∣ d → d ∣ 480 := by decide +kernel
  have hd := htest _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) h
  have hpos : 1 < Nat.card N := by
    have hp : 0 < Nat.card N := Nat.card_pos
    have hn : Nat.card N ≠ 1 := fun he => hne ((Subgroup.eq_bot_iff_card N).mpr he)
    omega
  have hNrad := order1680_no_solvable_normal_subgroup (order1680_normal_solvableRadical_eq_bot hrad N)
  rcases order3360_card_eq_sixty_or_one_twenty_of_dvd_480 (FiniteGrp.of N) hd hpos hNrad with h | h
  · exact false_of_order3360_normal_sixty G hG hrad N h
  · exact false_of_order3360_normal_one_twenty G hG hrad N h

private theorem order3360_radical_free_seven_count (G : FiniteGrp.{0}) [Fact (Nat.Prime 7)]
    (hG : Nat.card G = 3360)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) :
    Nat.card (Sylow 7 G) = 120 := by
  let P : Sylow 7 G := default
  have hp (S : Sylow 7 G) : Nat.card S = 7 ∧ S.index = 480 :=
    sylow_card_index_of_card_eq_prime_pow_mul S (a := 1) (k := 480) hG (by decide)
  have hne : Nat.card (Sylow 7 G) ≠ 1 := by
    intro h
    let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact false_of_normal_prime_of_order1680_radical_free hrad Nat.prime_seven
      ⟨(P : Subgroup G), P.normal_of_subsingleton, (hp P).1⟩
  have hpos : 1 < Nat.card (Sylow 7 G) := by have := Nat.card_pos (α := Sylow 7 G); omega
  let f := MulAction.toPermHom G (Sylow 7 G)
  have hf : Function.Injective f := by
    apply f.ker_eq_bot_iff.mp
    by_contra hn
    exact (not_dvd_card_sylow_action_ker_of_card_eq_prime (fun S => (hp S).1) hpos)
      (order3360_seven_dvd_of_normal_ne_bot G hG hrad f.ker hn)
  obtain ⟨h8, h15⟩ := order1680_sylow_seven_short_normalizer_bounds P (hp P).1 hf
  have hd : Nat.card (Sylow 7 G) ∣ 480 := (hp P).2 ▸ P.card_dvd_index
  have htest : ∀ d ∈ (480 : ℕ).divisors, 1 < d → d ≡ 1 [MOD 7] →
      d = 8 ∨ d = 15 ∨ d = 120 := by decide +kernel
  have hm := order3360_normalizer_mul_count P hG
  rcases htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hpos (card_sylow_modEq_one 7 G) with h | h | h
  · have hb := h8 h
    rw [h] at hm
    rw [show Nat.card (normalizer (P : Set G)) = 420 by omega] at hb
    norm_num at hb
  · have hb := h15 h
    rw [h] at hm
    rw [show Nat.card (normalizer (P : Set G)) = 224 by omega] at hb
    norm_num at hb
  · exact h

private theorem order3360_exclude_1120 (G : FiniteGrp.{0}) (h : Nat.card G = 1120)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) : False := by
  rcases order1120_normal_five_or_seven h with h | h
  · exact false_of_normal_prime_of_order1680_radical_free hrad Nat.prime_five h
  · exact false_of_normal_prime_of_order1680_radical_free hrad Nat.prime_seven h

theorem false_of_order3360_radical_free (G : FiniteGrp.{0}) (hG : Nat.card G = 3360)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥) : False := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hS := order3360_radical_free_seven_count G hG hrad
  have hp : 1 < Nat.card G := by rw [hG]; decide
  let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hp
  have hns : ¬ Group.IsSolvable G := by
    intro h
    let : Group.IsSolvable G := h
    exact top_ne_bot (hrad ⊤ inferInstance inferInstance)
  let : IsSimpleGroup G := by
    constructor
    intro N hN
    by_cases hb : N = ⊥
    · exact Or.inl hb
    right
    let : N.Normal := hN
    have h7 := order3360_seven_dvd_of_normal_ne_bot G hG hrad N hb
    have hlarge : 672 < Nat.card N := lt_of_not_ge (false_of_order3360_normal_seven_dvd hG hS N h7)
    have hd : Nat.card N ∣ 3360 := hG ▸ N.card_subgroup_dvd_card
    have htest : ∀ d ∈ (3360 : ℕ).divisors, 672 < d → 7 ∣ d →
        d ∣ 1680 ∨ d = 1120 ∨ d = 3360 := by decide +kernel
    have hNrad := order1680_normal_solvableRadical_eq_bot hrad N
    rcases htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hlarge h7 with h | h | h
    · have hcard : 1 < Nat.card (FiniteGrp.of N) := by
        change 1 < Nat.card N
        omega
      have hx := order1680_radical_free_terminal_orders (FiniteGrp.of N) h hcard hNrad
      change Nat.card N ∈ ({60, 120, 168, 336} : Finset ℕ) at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      omega
    · exact (order3360_exclude_1120 (FiniteGrp.of N) h (order1680_no_solvable_normal_subgroup hNrad)).elim
    · exact N.eq_top_of_card_eq (h.trans hG.symm)
  exact false_of_order3360_simple_of_sylow_seven_count hG hns hS

theorem order3360_radical_free_terminal_orders (G : FiniteGrp.{0}) (hd : Nat.card G ∣ 3360)
    (hp : 1 < Nat.card G) (hb : solvableRadical G = ⊥) :
    Nat.card G ∈ ({60, 120, 168, 336, 672} : Finset ℕ) := by
  have hrad := order1680_no_solvable_normal_subgroup hb
  have hns : ¬ Group.IsSolvable G := by
    intro h
    let : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hp
    let : Group.IsSolvable G := h
    exact top_ne_bot (hrad ⊤ inferInstance inferInstance)
  have hpr : 2 < (Nat.card G).primeFactors.card :=
    lt_of_not_ge fun h => hns (isSolvable_of_primeFactors_card_le_two G h)
  have htest : ∀ d ∈ (3360 : ℕ).divisors, 2 < d.primeFactors.card →
      d ∣ 1680 ∨ d = 480 ∨ d = 672 ∨ d = 1120 ∨ d = 3360 := by decide +kernel
  rcases htest _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hpr with h | h | h | h | h
  · have ht := order1680_radical_free_terminal_orders G h hp hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht ⊢
    tauto
  · rcases order3360_card_eq_sixty_or_one_twenty_of_dvd_480 G (h ▸ dvd_rfl) hp hrad with h | h <;> simp [h]
  · simp [h]
  · exact (order3360_exclude_1120 G h hrad).elim
  · exact (false_of_order3360_radical_free G h hrad).elim

end Erdos1160
