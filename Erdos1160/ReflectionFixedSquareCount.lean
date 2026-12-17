module

public import Erdos1160.ReflectionSquareRecurrence
public import Erdos1160.CentralFrattiniQuotientStep
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Counting prescribed-square lifts in finite binary groups
-/

@[expose] public section

namespace Erdos1160

open Subgroup

universe u v

variable {V : Type v} [AddCommGroup V] [Module (ZMod 2) V] [Finite V]

/-- Once the Frattini action and the element inducing the square are fixed,
only the fixed dimension of the Frattini action contributes to the cost
of lifting through the Frattini subgroup. -/
theorem card_fixed_square_binary_lifts_le {n : ℕ} (G : Type u) [Group G] [Finite G]
    (hG : Nat.card G = 2 ^ n)
    (q : (G ⧸ exponentTwoLayer (⊤ : Subgroup G)) ≃* Multiplicative V)
    (A : V →ₗ[ZMod 2] V) (hA : A.comp A = LinearMap.id) (x : G) :
    Nat.card (FixedSquareBinaryLifts q A x) ≤
      2 ^ ((Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) (A + LinearMap.id).range) *
        (n - Group.rank G)) := by
  induction n using Nat.strong_induction_on generalizing G with
  | h n ih =>
    let pG : IsPGroup 2 G := IsPGroup.of_card hG
    let R := exponentTwoLayer (⊤ : Subgroup G)
    by_cases hΦ : frattini G = ⊥
    · have hR : R = ⊥ := (exponentTwoLayer_top_eq_frattini pG).trans hΦ
      have hsub : Subsingleton (FixedSquareBinaryLifts q A x) := by
        constructor
        intro a b
        apply Subtype.ext
        ext g
        have hh := (a.property.1 g).trans (b.property.1 g).symm
        have hqeq := q.injective (Multiplicative.toAdd.injective hh)
        have hm := QuotientGroup.eq_iff_div_mem.mp hqeq
        change a.val g / b.val g ∈ R at hm
        rw [hR, mem_bot] at hm
        exact div_eq_one.mp hm
      have hle : Nat.card (FixedSquareBinaryLifts q A x) ≤ Nat.card (Fin 1) :=
        Nat.card_le_card_of_injective (fun _ => 0) fun a b _ => hsub.elim a b
      rw [Nat.card_fin] at hle
      exact hle.trans (Nat.succ_le_of_lt (Nat.two_pow_pos _))
    · let Z := centralFrattiniInvolutions G
      have hZc : Z ≤ center G := centralFrattiniInvolutions_le_center G
      have hZR : Z ≤ R := centralFrattiniInvolutions_le_exponentTwoLayer pG
      obtain ⟨s, hs, hsr, hZcard, hQcard, hQrank, hQmap⟩ :=
        exists_centralFrattiniInvolutions_quotient_step pG hG hΦ
      change Nat.card Z = 2 ^ s at hZcard
      change Nat.card (G ⧸ Z) = 2 ^ (n - s) at hQcard
      change Group.rank (G ⧸ Z) = Group.rank G at hQrank
      let p := QuotientGroup.mk' Z
      have hp : Function.Surjective p := QuotientGroup.mk'_surjective Z
      have pQ : IsPGroup 2 (G ⧸ Z) := pG.of_surjective p hp
      have hRmap : R.map p = exponentTwoLayer (⊤ : Subgroup (G ⧸ Z)) := by
        change (exponentTwoLayer ⊤).map p = _
        rw [exponentTwoLayer_top_eq_frattini pG, exponentTwoLayer_top_eq_frattini pQ]
        exact hQmap
      let : (R.map p).Normal := Subgroup.Normal.map (inferInstance : R.Normal) p hp
      let e : ((G ⧸ Z) ⧸ exponentTwoLayer (⊤ : Subgroup (G ⧸ Z))) ≃* (G ⧸ R) :=
        (QuotientGroup.quotientMulEquivOfEq hRmap.symm).trans
          (QuotientGroup.quotientQuotientEquivQuotient Z R hZR)
      let q' := e.trans q
      have hqq (g : G) :
          q' (QuotientGroup.mk (QuotientGroup.mk g : G ⧸ Z)) = q (QuotientGroup.mk g) := by
        simp [q', e, QuotientGroup.quotientMulEquivOfEq_mk]
        rfl
      obtain ⟨t, ⟨eZ⟩⟩ := Higman.finite_mulEquiv_binary_of_sq_eq_one
        (centralFrattiniInvolutions_sq_eq_one (P := G))
      have hc : Nat.card Z = 2 ^ t := by
        rw [Nat.card_congr eZ.toEquiv]
        change Nat.card (Fin t → ZMod 2) = _
        rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
      have ht : t = s := Nat.pow_right_injective Nat.prime_two.one_lt (hc.symm.trans hZcard)
      let r := Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) (A + LinearMap.id).range
      have hstep := card_fixed_square_binary_lifts_le_central_layer Z hZc hZR q q' hqq eZ A hA x
      have hind := ih (n - s) (by omega) (G ⧸ Z) hQcard q' (QuotientGroup.mk x)
      rw [Module.finrank_fin_fun, ht] at hstep
      change Nat.card (FixedSquareBinaryLifts q A x) ≤
        Nat.card (FixedSquareBinaryLifts q' A (QuotientGroup.mk x)) * 2 ^ (r * s) at hstep
      have hind' : Nat.card (FixedSquareBinaryLifts q' A (QuotientGroup.mk x)) ≤
          2 ^ (r * (n - s - Group.rank G)) := by
        rw [hQrank] at hind
        exact hind
      refine hstep.trans ((Nat.mul_le_mul_right _ hind').trans_eq ?_)
      rw [← pow_add, ← mul_add, show n - s - Group.rank G + s = n - Group.rank G by omega]

end Erdos1160

/-- info: 'Erdos1160.card_fixed_square_binary_lifts_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_fixed_square_binary_lifts_le
