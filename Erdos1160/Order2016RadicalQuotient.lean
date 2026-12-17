module

public import Erdos1160.SolvableRadicalChiefFactorRecurrence

import Erdos1160.External.Burnside.Burnside
import Erdos1160.OrderOneHundredSixtyEightNormalizer
import Erdos1160.PrimeSylowElements
import Erdos1160.SylowSevenEvenAction
import all Erdos1160.OrderFourHundredThirtyTwoSylow
import Mathlib.GroupTheory.Transfer

/-!
# The solvable radical quotients at order 2016

A nonsolvable quotient with trivial radical acts faithfully on its Sylow
seven subgroups. Degree eight leaves orders 168 and 336. Degree 36 leaves
504 and 1008 after the even-involution incidence argument excludes 2016.
-/

@[expose] public section

open Equiv

namespace Erdos1160

local instance order2016TerminalPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance order2016TerminalPrimeThree : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance order2016TerminalPrimeSeven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

private theorem isSolvable_of_card_dvd_two_prime_powers {G : Type*} [Group G] [Finite G]
    {p q a b : ℕ} [Fact p.Prime] [Fact q.Prime] (hd : Nat.card G ∣ p ^ a * q ^ b) :
    Group.IsSolvable G := by
  obtain ⟨u, v, hu, hv, hg⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp hu
  obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow (Fact.out : q.Prime)).mp hv
  exact burnside_solvable (p := p) (q := q) hg

private theorem isSolvable_of_self_normalizing_sylow_seven {G : Type*} [Group G] [Finite G]
    (hd : Nat.card G ∣ 2016) (P : Sylow 7 G) (hP : Nat.card P = 7)
    (hN : Nat.card (Subgroup.normalizer (P : Set G)) = 7) : Group.IsSolvable G := by
  let N := Subgroup.normalizer (P : Set G)
  have he : (P : Subgroup G) = N :=
    Subgroup.eq_of_le_of_card_ge P.le_normalizer (hN.trans hP.symm).le
  let : IsCyclic P := isCyclic_of_prime_card hP
  have hcent : N ≤ Subgroup.centralizer (P : Set G) := by
    rw [← he]
    exact Subgroup.le_centralizer (H := (P : Subgroup G))
  let t := MonoidHom.transferSylow P hcent
  let K := t.ker
  have hcomp : K.IsComplement' (P : Subgroup G) :=
    MonoidHom.ker_transferSylow_isComplement' P hcent
  have hK : Nat.card K ∣ 288 := by
    have h := (P : Subgroup G).card_mul_index
    rw [hcomp.index_eq_card, hP] at h
    have h' : 7 * Nat.card K ∣ 7 * 288 := h ▸ hd
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 7)).mp h'
  let : Group.IsSolvable K :=
    isSolvable_of_card_dvd_two_prime_powers (p := 2) (q := 3) (a := 5) (b := 2) hK
  have hq : Nat.card (G ⧸ K) = 7 ^ 1 := K.index_eq_card.symm.trans (hcomp.symm.index_eq_card.trans hP)
  let : Group.IsNilpotent (G ⧸ K) := (IsPGroup.of_card hq).isNilpotent
  exact Group.isSolvable_of_subgroup_quotient K

private theorem order2016_four_dvd_sylow_seven_centralizer {G : Type*} [Group G] [Finite G]
    (P : Sylow 7 G) (hP : Nat.card P = 7)
    (hN : Nat.card (Subgroup.normalizer (P : Set G)) = 56) :
    4 ∣ Nat.card (Subgroup.centralizer (P : Set G)) := by
  let C := Subgroup.centralizer (P : Set G)
  let a := (P : Subgroup G).normalizerMonoidHom
  let : IsCyclic P := isCyclic_of_prime_card hP
  let : Finite (MulAut P) := Finite.of_injective
    (fun f : MulAut P => (f : P → P)) DFunLike.coe_injective
  have hAut : Nat.card (MulAut P) = 6 := by rw [IsCyclic.card_mulAut, hP]; decide
  have hr₆ : Nat.card a.range ∣ 6 := hAut ▸ a.range.card_subgroup_dvd_card
  have hker : Nat.card a.ker = Nat.card C := by
    rw [Subgroup.normalizerMonoidHom_ker]
    exact Nat.card_congr
      (Subgroup.subgroupOfEquivOfLe (Subgroup.centralizer_le_normalizer (P : Set G))).toEquiv
  have hprod : Nat.card C * Nat.card a.range = 56 := by
    rw [← hker]
    exact (Subgroup.card_ker_mul_card_range a).trans hN
  have hr₅₆ : Nat.card a.range ∣ 56 := ⟨Nat.card C, by simpa only [mul_comm] using hprod.symm⟩
  have hr₂ : Nat.card a.range ∣ 2 := Nat.dvd_gcd hr₅₆ hr₆
  change 4 ∣ Nat.card C
  rcases (Nat.dvd_prime Nat.prime_two).mp hr₂ with hr | hr <;> rw [hr] at hprod <;> omega

private theorem no_faithful_order2016_action_degree_thirty_six {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 2016) (hP : ∀ P : Sylow 7 G, Nat.card P = 7)
    (hdeg : Nat.card (Sylow 7 G) = 36)
    (hf : Function.Injective (MulAction.toPermHom G (Sylow 7 G))) : False := by
  classical
  let : Fintype (Sylow 7 G) := Fintype.ofFinite _
  let s := Perm.sign.comp (MulAction.toPermHom G (Sylow 7 G))
  let L := s.ker
  apply no_faithful_sylow_seven_action_degree_thirty_six_of_even_centralizers hP hdeg hf L
  · intro P
    let C := Subgroup.centralizer (P : Set G)
    let d := s.comp C.subtype
    have hN : Nat.card (Subgroup.normalizer (P : Set G)) = 56 := by
      have h := (Subgroup.normalizer (P : Set G)).card_mul_index
      rw [← P.card_eq_index_normalizer, hdeg, hG] at h
      omega
    have hC : 4 ∣ Nat.card C := order2016_four_dvd_sylow_seven_centralizer P (hP P) hN
    have hUnits : Nat.card ℤˣ = 2 := Nat.card_eq_fintype_card.trans Fintype.card_units_int
    have hdR : Nat.card d.range ∣ 2 := hUnits ▸ d.range.card_subgroup_dvd_card
    have hdK : d.ker = (C ⊓ L : Subgroup G).subgroupOf C := by
      ext x
      exact ⟨fun h => ⟨x.property, h⟩, fun h => h.2⟩
    have hprod := Subgroup.card_ker_mul_card_range d
    rw [hdK, Nat.card_congr (Subgroup.subgroupOfEquivOfLe inf_le_left).toEquiv] at hprod
    change 2 ∣ Nat.card (C ⊓ L : Subgroup G)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdR with hr | hr <;> rw [hr] at hprod <;> omega
  · intro t
    exact MonoidHom.mem_ker.mp t.property

private theorem order2016_terminal_order_of_radical_free {G : Type*} [Group G] [Finite G]
    (hd : Nat.card G ∣ 2016) (hNS : ¬ Group.IsSolvable G)
    (hR : ∀ K : Subgroup G, K.Normal → Group.IsSolvable K → K = ⊥) :
    Nat.card G = 168 ∨ Nat.card G = 336 ∨ Nat.card G = 504 ∨ Nat.card G = 1008 := by
  classical
  have h7 : 7 ∣ Nat.card G := by
    by_contra h
    have h' : Nat.card G ∣ 2 ^ 5 * 3 ^ 2 :=
      (Nat.prime_seven.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right hd
    exact hNS (isSolvable_of_card_dvd_two_prime_powers h')
  have h3 : 3 ∣ Nat.card G := by
    by_contra h
    have h' : Nat.card G ∣ 2 ^ 5 * 7 ^ 1 :=
      ((Nat.prime_three.coprime_iff_not_dvd.mpr h).symm.pow_right 2).dvd_of_dvd_mul_right hd
    exact hNS (isSolvable_of_card_dvd_two_prime_powers h')
  let k := Nat.card G / 7
  have hk : Nat.card G = 7 * k := (Nat.mul_div_cancel' h7).symm
  have hkd : k ∣ 288 := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 7)).mp (hk ▸ hd)
  have hP (P : Sylow 7 G) : Nat.card P = 7 ∧ P.index = k :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) hk
      (fun h => (by decide : ¬ 7 ∣ 288) (h.trans hkd))
  let P : Sylow 7 G := default
  have hpdiv : Nat.card (Sylow 7 G) ∣ 288 := ((hP P).2 ▸ P.card_dvd_index).trans hkd
  have htest : ∀ d : Fin 289, (d : ℕ) ∣ 288 → (d : ℕ) ≡ 1 [MOD 7] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 8 ∨ (d : ℕ) = 36 ∨ (d : ℕ) = 288 := by decide +kernel
  have hdeg : Nat.card (Sylow 7 G) = 1 ∨ Nat.card (Sylow 7 G) = 8 ∨
      Nat.card (Sylow 7 G) = 36 ∨ Nat.card (Sylow 7 G) = 288 :=
    htest ⟨Nat.card (Sylow 7 G), Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hpdiv)⟩
      hpdiv (card_sylow_modEq_one 7 G)
  let f := MulAction.toPermHom G (Sylow 7 G)
  let M := Subgroup.normalizer (P : Set G)
  have hMprod : Nat.card M * Nat.card (Sylow 7 G) = Nat.card G :=
    P.card_eq_index_normalizer.symm ▸ M.card_mul_index
  have hF (hc : 1 < Nat.card (Sylow 7 G)) : Function.Injective f := by
    have hnd : ¬ 7 ∣ Nat.card f.ker :=
      sylow_order_not_dvd_card_action_kernel (a := 1) (fun Q => (hP Q).1) hc
    have hKd : Nat.card f.ker ∣ 2 ^ 5 * 3 ^ 2 :=
      (Nat.prime_seven.coprime_iff_not_dvd.mpr hnd).symm.dvd_of_dvd_mul_right
        (f.ker.card_subgroup_dvd_card.trans hd)
    exact (MonoidHom.ker_eq_bot_iff f).mp
      (hR f.ker inferInstance (isSolvable_of_card_dvd_two_prime_powers hKd))
  rcases hdeg with h1 | h8 | h36 | h288
  · let : Subsingleton (Sylow 7 G) := Finite.card_le_one_iff_subsingleton.mp h1.le
    let : (P : Subgroup G).Normal := P.normal_of_subsingleton
    let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
    let : Group.IsSolvable P := inferInstance
    have hp := hR (P : Subgroup G) inferInstance inferInstance
    have h := (Subgroup.eq_bot_iff_card _).mp hp
    rw [(hP P).1] at h
    omega
  · let e : Sylow 7 G ≃ Fin 8 := (Finite.equivFin _).trans (finCongr h8)
    let u := e.permCongrHom.toMonoidHom.comp f
    have hu : Function.Injective u := e.permCongrHom.injective.comp (hF (by rw [h8]; decide))
    have hc : Nat.card (P.toSubgroup.map u) = 7 :=
      (Subgroup.card_map_of_injective hu).trans (hP P).1
    have hn : Nat.card M ≤ 42 := calc
      _ = Nat.card (M.map u) := (Subgroup.card_map_of_injective hu).symm
      _ ≤ _ := Subgroup.card_le_of_le (Subgroup.le_normalizer_map u)
      _ ≤ 42 := card_normalizer_order_seven_perm_eight_le _ hc
    have hle : Nat.card G ≤ 336 := by rw [← hMprod, h8]; omega
    have h8d : 8 ∣ Nat.card G := ⟨Nat.card M, by rw [← hMprod, h8, mul_comm]⟩
    have hc : ∀ d : Fin 337, (d : ℕ) ∣ 2016 → 3 ∣ (d : ℕ) → 7 ∣ (d : ℕ) → 8 ∣ (d : ℕ) →
        (d : ℕ) = 168 ∨ (d : ℕ) = 336 := by decide +kernel
    rcases hc ⟨_, Nat.lt_succ_of_le hle⟩ hd h3 h7 h8d with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · have hMd : Nat.card M ∣ 56 := by
      apply (Nat.mul_dvd_mul_iff_right (by decide : 0 < 36)).mp
      have hm : Nat.card M * 36 = Nat.card G := h36 ▸ hMprod
      change Nat.card M * 36 ∣ 2016
      rwa [hm]
    have hPM : 7 ∣ Nat.card M := (hP P).1 ▸ Subgroup.card_dvd_of_le P.le_normalizer
    have hc : ∀ d : Fin 57, (d : ℕ) ∣ 56 → 7 ∣ (d : ℕ) →
        (d : ℕ) = 7 ∨ (d : ℕ) = 14 ∨ (d : ℕ) = 28 ∨ (d : ℕ) = 56 := by decide +kernel
    have hMcases : Nat.card M = 7 ∨ Nat.card M = 14 ∨ Nat.card M = 28 ∨ Nat.card M = 56 :=
      hc ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hMd)⟩ hMd hPM
    rcases hMcases with h | h | h | h
    · exact (hNS (isSolvable_of_self_normalizing_sylow_seven hd P (hP P).1 h)).elim
    · exact Or.inr (Or.inr (Or.inl (by rw [← hMprod, h36, h])))
    · exact Or.inr (Or.inr (Or.inr (by rw [← hMprod, h36, h])))
    · exact (no_faithful_order2016_action_degree_thirty_six
        (by rw [← hMprod, h36, h]) (fun Q => (hP Q).1) h36 (hF (by rw [h36]; decide))).elim
  · have hMd : Nat.card M ∣ 7 := by
      apply (Nat.mul_dvd_mul_iff_right (by decide : 0 < 288)).mp
      have hm : Nat.card M * 288 = Nat.card G := h288 ▸ hMprod
      change Nat.card M * 288 ∣ 2016
      rwa [hm]
    have hPM : 7 ∣ Nat.card M := (hP P).1 ▸ Subgroup.card_dvd_of_le P.le_normalizer
    exact (hNS (isSolvable_of_self_normalizing_sylow_seven hd P (hP P).1
      (Nat.dvd_antisymm hMd hPM))).elim

/-- The radical quotient of a nonsolvable group of order 2016 has one
of the four listed orders. -/
theorem order2016_radical_quotient_cover (E : FiniteGrp.{0}) (hE : Nat.card E = 2016)
    (hNS : ¬ Group.IsSolvable E) :
    HasSolvableRadicalQuotientOrder 168 E ∨ HasSolvableRadicalQuotientOrder 336 E ∨
      HasSolvableRadicalQuotientOrder 504 E ∨ HasSolvableRadicalQuotientOrder 1008 E := by
  let R := solvableRadical E
  have hq : Nat.card (E ⧸ R) ∣ 2016 := hE ▸ R.index_eq_card ▸ R.index_dvd_card
  have hqNS : ¬ Group.IsSolvable (E ⧸ R) := by
    intro h
    let : Group.IsSolvable (E ⧸ R) := h
    exact hNS (Group.isSolvable_of_subgroup_quotient R)
  exact order2016_terminal_order_of_radical_free hq hqNS
    (quotient_solvableRadical_no_solvable_normal_subgroup E)

end Erdos1160

/--
info: 'Erdos1160.order2016_radical_quotient_cover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order2016_radical_quotient_cover
