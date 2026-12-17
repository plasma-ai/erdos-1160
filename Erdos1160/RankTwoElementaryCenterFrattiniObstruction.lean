module

public import Erdos1160.ElementaryFrattiniAction
public import Erdos1160.ElementaryFrattiniSquareAction
public import Erdos1160.OrderThirtyTwoRankCover
import Erdos1160.PrimeSquareAutOrder
import Mathlib.Tactic.Group

/-!
# An elementary center obstruction for rank-two Frattini kernels

If the Frattini kernel has elementary center equal to its own Frattini
subgroup, and its Frattini quotient has order four, the ambient squares
cannot generate the kernel.
-/

@[expose] public section

set_option autoImplicit false

open Subgroup

namespace Erdos1160

/-- A finite group of order 1024 cannot have a Frattini subgroup whose
Frattini quotient has order four and whose center equals its elementary
Frattini subgroup. -/
theorem rank_two_elementary_center_not_frattini {P : Type} [Group P] [Finite P]
    (hPcard : Nat.card P = 1024)
    (hZ : frattini (frattini P) = center (frattini P))
    (hZsq : ∀ z ∈ frattini (frattini P), z ^ 2 = 1)
    (hV : Nat.card ((frattini P) ⧸ frattini (frattini P)) = 4) : False := by
  let N := frattini P
  let V := N ⧸ frattini N
  let η : P →* MulAut N := MulAut.conjNormal
  let ρ : P →* MulAut V := (frattiniQuotientMulAut N).comp η
  let q : N →* V := QuotientGroup.mk' (frattini N)
  have hP : IsPGroup 2 P := IsPGroup.of_card (n := 10) hPcard
  have hN := hP.to_subgroup N
  let s (x : P) : N := ⟨x ^ 2, exponentTwoLayer_top_eq_frattini hP ▸
    square_mem_exponentTwoLayer (mem_top x)⟩
  have hρ (x : P) (a : N) : ρ x (q a) = q (η x a) := rfl
  have hconj (x : P) (a : N) : (η x a : P) = x * (a : P) * x⁻¹ :=
    MulAut.conjNormal_apply x a
  have hfixedSquare (x : P) : ρ x (q (s x)) = q (s x) := by
    rw [hρ]
    apply congrArg q
    apply Subtype.ext
    rw [hconj]
    change x * x ^ 2 * x⁻¹ = x ^ 2
    group
  have htrivialSquare (x : P) (hx : ρ x = 1) : q (s x) = 1 := by
    have hη : frattiniQuotientMulAut N (η x) = 1 := hx
    have hηfix (z : N) (hz : z ∈ frattini N) : η x z = z :=
      mulAut_apply_eq_self_of_central_elementary_frattini hN hZ.le hZsq (η x) hη z hz
    have hηsq : (η x) ^ 2 = 1 := by
      apply MulEquiv.ext
      intro a
      have ha : q (η x a) = q a := by rw [← hρ, hx, MulAut.one_apply]
      have hδ : η x a / a ∈ frattini N := QuotientGroup.eq_iff_div_mem.mp ha
      let z := η x a / a
      have hz : η x a = z * a := (div_mul_cancel (η x a) a).symm
      calc
        ((η x) ^ 2) a = η x (η x a) := by rw [pow_two, MulAut.mul_apply]
        _ = η x (z * a) := congrArg (η x) hz
        _ = z * η x a := by rw [map_mul, hηfix z hδ]
        _ = z * (z * a) := congrArg (z * ·) hz
        _ = a := by rw [← mul_assoc, ← pow_two, hZsq z hδ, one_mul]
        _ = (1 : MulAut N) a := rfl
    have hcenter : s x ∈ center N := by
      apply mem_center_iff.mpr
      intro a
      have hc : η (x ^ 2) = 1 := (map_pow η x 2).trans hηsq
      have he := congrArg Subtype.val (DFunLike.congr_fun hc a)
      rw [hconj, MulAut.one_apply] at he
      apply Subtype.ext
      change (a : P) * x ^ 2 = x ^ 2 * (a : P)
      calc
        _ = (x ^ 2 * (a : P) * (x ^ 2)⁻¹) * x ^ 2 := congrArg (· * x ^ 2) he.symm
        _ = _ := by group
    exact (QuotientGroup.eq_one_iff (s x)).mpr (hZ.symm ▸ hcenter)
  have hproper (L : Subgroup V) (hne : L ≠ ⊤)
      (hstable : ∀ (x : P) (v : V), v ∈ L → ρ x v ∈ L)
      (hsquares : ∀ x : P, q (s x) ∈ L) : False := by
    let M := (L.comap q).map N.subtype
    let : M.Normal := ⟨fun _ ha x => by
      obtain ⟨a, ha, rfl⟩ := ha
      change x * (a : P) * x⁻¹ ∈ M
      rw [← hconj]
      refine ⟨η x a, ?_, rfl⟩
      change q (η x a) ∈ L
      rw [← hρ]
      exact hstable x (q a) ha⟩
    have hs (x : P) : x ^ 2 ∈ M := ⟨s x, hsquares x, rfl⟩
    have hNM : N ≤ M := frattini_le_normal_of_squares_mem hP M hs
    apply hne
    rw [eq_top_iff]
    intro v _
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (frattini N) v
    obtain ⟨b, hb, hab⟩ := hNM a.property
    have he : b = a := Subtype.ext hab
    exact he ▸ hb
  let : Finite (MulAut V) := Finite.of_injective
    (fun a : MulAut V => (a : V → V)) DFunLike.coe_injective
  have hd₁ : Nat.card ρ.range ∣ 1024 := hPcard ▸ Subgroup.card_range_dvd ρ
  have hd₂ : Nat.card ρ.range ∣ 6 :=
    ρ.range.card_subgroup_dvd_card.trans (card_mulAut_prime_square_dvd Nat.prime_two hV)
  have hd : Nat.card ρ.range ∣ 2 := by
    simpa only [show Nat.gcd 1024 6 = 2 by decide] using Nat.dvd_gcd hd₁ hd₂
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with hone | htwo
  · have hsub : Subsingleton ρ.range :=
      (Finite.card_le_one_iff_subsingleton).mp (Nat.le_of_eq hone)
    have hρone (x : P) : ρ x = 1 :=
      congrArg Subtype.val (Subsingleton.elim (ρ.rangeRestrict x) 1)
    let : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp
      (hV.symm ▸ (by decide : 1 < 4))
    exact hproper ⊥ bot_ne_top
      (fun x v hv => by rwa [hρone x, MulAut.one_apply])
      (fun x => by
        rw [htrivialSquare x (hρone x)]
        exact one_mem _)
  · obtain ⟨β, hβ, hunique⟩ := (Nat.card_eq_two_iff' (1 : ρ.range)).mp htwo
    have hposs (x : P) : ρ x = 1 ∨ ρ x = β.val := by
      by_cases h : ρ.rangeRestrict x = 1
      · exact Or.inl (congrArg Subtype.val h)
      · exact Or.inr (congrArg Subtype.val (hunique _ h))
    let L := β.val.toMonoidHom.eqLocus (MonoidHom.id V)
    have hne : L ≠ ⊤ := by
      intro he
      apply hβ
      apply Subtype.ext
      apply MulEquiv.ext
      intro v
      have hv : v ∈ L := by rw [he]; exact mem_top v
      exact hv
    apply hproper L hne
    · intro x v hv
      change β.val v = v at hv
      change β.val (ρ x v) = ρ x v
      rcases hposs x with hx | hx
      · rwa [hx, MulAut.one_apply]
      · rwa [hx, hv]
    · intro x
      change β.val (q (s x)) = q (s x)
      rcases hposs x with hx | hx
      · rw [htrivialSquare x hx, map_one]
      · exact hx ▸ hfixedSquare x

private instance (j : Fin 95) : Fintype (OrderThirtyTwoRankModel j) :=
  inferInstanceAs (Fintype (Fin 16 × ZMod 2))

private instance (j : Fin 95) : DecidableEq (OrderThirtyTwoRankModel j) :=
  inferInstanceAs (DecidableEq (Fin 16 × ZMod 2))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
private theorem rankTwoElementaryCenter_chart (j : Fin 95) (hj : j = 26 ∨ j = 33 ∨ j = 40) :
    (orderThirtyTwoRankChart j).rank = 2 ∧
      Fintype.card (center (OrderThirtyTwoRankModel j)) = 8 ∧
      (∀ a : OrderThirtyTwoRankModel j, a ^ 2 ∈ center (OrderThirtyTwoRankModel j)) ∧
      (∀ a : OrderThirtyTwoRankModel j, a ∈ center (OrderThirtyTwoRankModel j) → a ^ 2 = 1) := by
  rcases hj with rfl | rfl | rfl <;> decide +kernel

/-- The elementary-center order-32 models at charts 26, 33 and 40 cannot be
the Frattini subgroup of a group of order 1024. -/
theorem orderThirtyTwo_rankTwoElementaryCenter_not_frattini (P : Type) [Group P] [Finite P]
    (hPcard : Nat.card P = 1024) (j : Fin 95) (hj : j = 26 ∨ j = 33 ∨ j = 40) :
    ¬ Nonempty ((frattini P) ≃* OrderThirtyTwoRankModel j) := by
  rintro ⟨e⟩
  obtain ⟨hrank, hcenter, hsquares, hcenterSq⟩ := rankTwoElementaryCenter_chart j hj
  let N := frattini P
  have hP : IsPGroup 2 P := IsPGroup.of_card (n := 10) hPcard
  have hN := hP.to_subgroup N
  have hV : Nat.card (N ⧸ frattini N) = 4 := by
    rw [card_frattini_quotient_two_pow_rank hN, Group.rank_congr e,
      orderThirtyTwoRankModel_rank j, hrank]
    decide
  have hNcard : Nat.card N = 32 :=
    (Nat.card_congr e.toEquiv).trans ((Nat.card_congr (orderThirtyTwoRankEquiv j)).trans
      (Nat.card_fin 32))
  have hΦcard : Nat.card (frattini N) = 8 := by
    rw [(frattini N).card_eq_card_quotient_mul_card_subgroup, hV] at hNcard
    omega
  have hCcard : Nat.card (center N) = 8 := by
    rw [Nat.card_congr (centerCongr e).toEquiv, Nat.card_eq_fintype_card, hcenter]
  have hle : frattini N ≤ center N := by
    apply frattini_le_normal_of_squares_mem hN
    intro a
    apply mem_center_iff.mpr
    intro b
    apply e.injective
    rw [map_mul, map_mul, map_pow]
    exact mem_center_iff.mp (hsquares (e a)) (e b)
  have hZ := eq_of_le_of_card_ge hle (hCcard.trans hΦcard.symm).le
  apply rank_two_elementary_center_not_frattini hPcard hZ _ hV
  intro a ha
  apply e.injective
  rw [map_pow, map_one]
  exact hcenterSq (e a) (centerCongr e ⟨a, hle ha⟩).property

end Erdos1160

/-- info: 'Erdos1160.rank_two_elementary_center_not_frattini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_two_elementary_center_not_frattini

/-- info: 'Erdos1160.orderThirtyTwo_rankTwoElementaryCenter_not_frattini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.orderThirtyTwo_rankTwoElementaryCenter_not_frattini
