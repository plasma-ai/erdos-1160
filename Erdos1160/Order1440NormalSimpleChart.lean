module

public import Erdos1160.Order1440MarkedAction
public import Erdos1160.OrderThreeHundredSixtySimpleSylowThree

import Mathlib.Logic.Equiv.Option
import Mathlib.GroupTheory.Nilpotent

/-!
# A normal simple subgroup supplies the degree-ten chart

The quotient has order two or four, so the ambient group and its normal
simple subgroup have the same Sylow three subgroups. The action kernel
injects into that quotient and is trivial if the solvable radical is trivial.
-/

@[expose] public section

open Equiv MulAction

namespace Erdos1160

/-- A faithful Sylow action with trivial intersections and ten points
supplies the order-1440 chart. -/
theorem order1440_degree_ten_chart_of_sylow_three_ti
    (G : FiniteGrp.{0}) (hG : Nat.card G = 1440) [Fact (Nat.Prime 3)]
    (h3 : Nat.card (Sylow 3 G) = 10)
    (hu : Function.Injective (MulAction.toPermHom G (Sylow 3 G)))
    (hti : ∀ {P Q : Sylow 3 G} {x : G}, x ≠ 1 → x ∈ (P : Subgroup G) →
      x ∈ (Q : Subgroup G) → P = Q) : HasOrder1440DegreeTenChart G := by
  classical
  let P : Sylow 3 G := default
  have hP : Nat.card P = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 160) hG (by decide)).1
  let : Nontrivial (Sylow 3 G) := Finite.one_lt_card_iff_nontrivial.mp (by rw [h3]; decide)
  obtain ⟨Q, hQP⟩ := exists_ne P
  have hfix (a : P) : (a : G) • P = P :=
    Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer a.property)
  let f (a : P) : {R : Sylow 3 G // R ≠ P} := ⟨(a : G) • Q, by
    intro he
    have hh := congrArg (fun R : Sylow 3 G => ((a : G)⁻¹) • R) he
    have hi : ((a : G)⁻¹) • P = P := hfix a⁻¹
    exact hQP (by simpa only [← mul_smul, inv_mul_cancel, one_smul, hi] using hh)⟩
  have hf : Function.Injective f := by
    intro a b h
    have he : (a : G) • Q = (b : G) • Q := congrArg Subtype.val h
    have hfixQ : ((a : G)⁻¹ * b) • Q = Q := by
      rw [mul_smul, ← he, ← mul_smul, inv_mul_cancel, one_smul]
    have hab : (a : G)⁻¹ * b ∈ (P : Subgroup G) ⊓ Subgroup.normalizer (Q : Set G) :=
      ⟨P.mul_mem (P.inv_mem a.property) b.property, Sylow.smul_eq_iff_mem_normalizer.mp hfixQ⟩
    rw [P.isPGroup'.inf_normalizer_sylow Q] at hab
    have h1 : (a : G)⁻¹ * b = 1 := by
      by_contra hn
      exact hQP (hti hn hab.1 hab.2).symm
    exact Subtype.ext (inv_mul_eq_one.mp h1)
  have hsize : Nat.card P = Nat.card {R : Sylow 3 G // R ≠ P} := by
    have he := Nat.card_congr (Equiv.optionSubtypeNe P)
    rw [Finite.card_option, h3] at he
    omega
  have hsurj := ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf, hsize⟩).2
  refine order1440_degree_ten_chart_of_marked_action G hG (Sylow 3 G) h3 hu P Q hQP ?_
  intro R hR
  obtain ⟨x, hx⟩ := hsurj ⟨R, hR⟩
  exact ⟨x, hfix x, congrArg Subtype.val hx⟩

/-- A radical-free group of order 1440 with a normal simple subgroup of order
360 or 720 inherits a faithful degree-ten chart from that subgroup. -/
theorem order1440_degree_ten_chart_of_normal_simple
    (G : FiniteGrp.{0}) (hG : Nat.card G = 1440)
    (hrad : ∀ N : Subgroup G, N.Normal → Group.IsSolvable N → N = ⊥)
    (S : Subgroup G) [S.Normal] [IsSimpleGroup S]
    (hS : Nat.card S = 360 ∨ Nat.card S = 720) [Fact (Nat.Prime 3)]
    (hS3 : Nat.card (Sylow 3 S) = 10)
    (hTI : ∀ {P Q : Sylow 3 S} {x : S}, x ≠ 1 → x ∈ (P : Subgroup S) →
      x ∈ (Q : Subgroup S) → P = Q) : HasOrder1440DegreeTenChart G := by
  classical
  have hindex : S.index = 4 ∨ S.index = 2 := by
    have h := S.card_mul_index
    rw [hG] at h
    rcases hS with hS | hS <;> rw [hS] at h <;> omega
  have hp (P : Sylow 3 G) : Nat.card P = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 160) hG (by decide)).1
  have hle (P : Sylow 3 G) : (P : Subgroup G) ≤ S := by
    have hc : (9 : ℕ).Coprime S.index := by rcases hindex with h | h <;> rw [h] <;> decide
    exact Subgroup.relIndex_eq_one.mp (Nat.eq_one_of_dvd_coprimes hc
      (hp P ▸ S.relIndex_dvd_card (P : Subgroup G))
      (S.relIndex_dvd_index_of_normal (P : Subgroup G)))
  let r : Sylow 3 G ≃ Sylow 3 S := Equiv.ofBijective (fun P => P.subtype (hle P)) ⟨
    fun _ _ h => Sylow.subtype_injective h, by
      intro R
      obtain ⟨P, hp⟩ := R.exists_comap_subtype_eq
      exact ⟨P, Sylow.ext hp⟩⟩
  have hr (x : S) (P : Sylow 3 G) : r ((x : G) • P) = x • r P :=
    (Sylow.smul_subtype (hle P) x).symm
  have h3 : Nat.card (Sylow 3 G) = 10 := (Nat.card_congr r).trans hS3
  let u := MulAction.toPermHom G (Sylow 3 G)
  let uS := u.domRestrict S
  have htop : uS.ker ≠ ⊤ := by
    intro ht
    let : Nontrivial (Sylow 3 G) := Finite.one_lt_card_iff_nontrivial.mp (by rw [h3]; decide)
    let P : Sylow 3 G := default
    obtain ⟨Q, hQP⟩ := exists_ne P
    obtain ⟨x, hx⟩ := exists_smul_eq S (r P) (r Q)
    have hx' : (x : G) • P = Q := r.injective ((hr x P).trans hx)
    have hker : uS x = 1 := MonoidHom.mem_ker.mp (ht.symm ▸ Subgroup.mem_top x)
    have he := congrArg (fun y : Perm (Sylow 3 G) => y P) hker
    exact hQP (hx'.symm.trans he)
  have hbS : uS.ker = ⊥ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal uS.ker).resolve_right htop
  have hbsub : u.ker.subgroupOf S = ⊥ := by rw [← MonoidHom.ker_domRestrict]; exact hbS
  have hd : Disjoint u.ker S := Subgroup.subgroupOf_eq_bot.mp hbsub
  let q := (QuotientGroup.mk' S).domRestrict u.ker
  have hq : Function.Injective q := by
    rw [← MonoidHom.ker_eq_bot_iff, show q.ker = S.subgroupOf u.ker by
      rw [MonoidHom.ker_domRestrict, QuotientGroup.ker_mk'], Subgroup.subgroupOf_eq_bot]
    exact hd.symm
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hS2 : IsPGroup 2 (G ⧸ S) := by
    rcases hindex with h | h
    · exact IsPGroup.of_card (n := 2) (S.index_eq_card.symm.trans h)
    · exact IsPGroup.of_card (n := 1) (S.index_eq_card.symm.trans h)
  let : Group.IsNilpotent (G ⧸ S) := hS2.isNilpotent
  have hks : Group.IsSolvable u.ker := Group.isSolvable_of_isSolvable_injective hq
  have hu := u.ker_eq_bot_iff.mp (hrad u.ker inferInstance hks)
  apply order1440_degree_ten_chart_of_sylow_three_ti G hG h3 hu
  intro P Q x hx hxP hxQ
  let y : S := ⟨x, hle P hxP⟩
  have hy : y ≠ 1 := fun h => hx (congrArg Subtype.val h)
  exact r.injective (hTI hy (show y ∈ r P from hxP) (show y ∈ r Q from hxQ))

end Erdos1160

/-- info: 'Erdos1160.order1440_degree_ten_chart_of_normal_simple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1440_degree_ten_chart_of_normal_simple
