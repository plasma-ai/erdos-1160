module

public import Erdos1160.Order1040SylowFixedPoints
public import Erdos1160.PrimeSylowElements
public import Mathlib.GroupTheory.GroupAction.ConjAct

@[expose] public section

open Subgroup MulAction

namespace Erdos1160

theorem inverted_fives_mul_four_le_conjugacy_class {G : Type*} [Group G] [Finite G] [Fact (Nat.Prime 5)]
    (t : G) (hP : ∀ P : Sylow 5 G, Nat.card P = 5) :
    Nat.card {P : Sylow 5 G // InvertsSubgroup t P} * 4 ≤ Nat.card (ConjClasses.mk t).carrier := by
  classical
  let I := {P : Sylow 5 G // InvertsSubgroup t P}
  let X := Σ P : I, {z : P.val // z ≠ 1}
  have hord (P : I) (z : {z : P.val // z ≠ 1}) : orderOf (z.val : G) = 5 := by
    have hd := P.val.toSubgroup.orderOf_dvd_natCard z.val.property
    rw [hP] at hd
    rcases (Nat.dvd_prime Nat.prime_five).mp hd with h | h
    · exact (z.property (Subtype.ext (orderOf_eq_one_iff.mp h))).elim
    · exact h
  have hgen (P : I) (z : {z : P.val // z ≠ 1}) : zpowers (z.val : G) = P.val.toSubgroup := by
    apply eq_of_le_of_card_ge (zpowers_le.mpr z.val.property)
    rw [Nat.card_zpowers, hord, hP]
  have hcon (P : I) (z : {z : P.val // z ≠ 1}) : IsConj t ((z.val : G) * t) := by
    let y : G := z.val
    have h5 : y ^ 5 = 1 := (hord P z) ▸ pow_orderOf_eq_one y
    have hmove := P.property ((y ^ 3)⁻¹) (P.val.toSubgroup.inv_mem (P.val.toSubgroup.pow_mem z.val.property 3))
    have hfix : t * (y ^ 3)⁻¹ = y ^ 3 * t := by
      simpa only [inv_inv] using (mul_inv_eq_iff_eq_mul.mp hmove)
    refine isConj_iff.mpr ⟨y ^ 3, ?_⟩
    change y ^ 3 * t * (y ^ 3)⁻¹ = y * t
    rw [mul_assoc, hfix, ← mul_assoc, ← pow_add, show 3 + 3 = 5 + 1 by decide, pow_succ, h5, one_mul]
  let f (q : X) : (ConjClasses.mk t).carrier :=
    ⟨(q.2.val : G) * t, ConjClasses.mem_carrier_iff_mk_eq.mpr
      (ConjClasses.mk_eq_mk_iff_isConj.mpr (hcon q.1 q.2).symm)⟩
  have hi : Function.Injective f := by
    rintro ⟨P, x⟩ ⟨Q, y⟩ he
    have hval : (x.val : G) = (y.val : G) := mul_right_cancel (congrArg Subtype.val he)
    have hPQ : P = Q := Subtype.ext (Sylow.ext ((hgen P x).symm.trans ((congrArg zpowers hval).trans (hgen Q y))))
    subst Q
    exact congrArg (Sigma.mk P) (Subtype.ext (Subtype.ext hval))
  have hlocal (P : I) : Nat.card {z : P.val // z ≠ 1} = 4 := by
    let S : Set P.val := {1}
    have h := Set.ncard_compl S
    rw [Set.ncard_singleton, hP] at h
    exact h
  let : Fintype I := Fintype.ofFinite _
  let (P : I) : Fintype {z : P.val // z ≠ 1} := Fintype.ofFinite _
  have hX : Nat.card X = Nat.card I * 4 := by
    rw [show X = (Σ P : I, {z : P.val // z ≠ 1}) from rfl,
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp [← Nat.card_eq_fintype_card, hlocal]
  exact hX ▸ Nat.card_le_card_of_injective f hi

theorem normalized_fives_mul_four_le_centralized_add_class {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 5)] (t : G) (ht : t ^ 2 = 1) (hP : ∀ P : Sylow 5 G, Nat.card P = 5) :
    4 * Nat.card (fixedBy (Sylow 5 G) t) ≤
      4 * Nat.card {Q : Sylow 5 G // t ∈ centralizer (Q : Set G)} + Nat.card (ConjClasses.mk t).carrier := by
  classical
  let U : Set (Sylow 5 G) := {Q | t ∈ centralizer (Q : Set G)}
  let V : Set (Sylow 5 G) := {Q | InvertsSubgroup t Q}
  have hsub : fixedBy (Sylow 5 G) t ⊆ U ∪ V := by
    intro Q hQ
    exact involution_centralizes_or_inverts_prime_subgroup Q.toSubgroup (hP Q) ht
      (Sylow.smul_eq_iff_mem_normalizer.mp (mem_fixedBy.mp hQ))
  have hle := (Set.ncard_le_ncard hsub).trans (Set.ncard_union_le U V)
  simp only [← Nat.card_coe_set_eq] at hle
  have h := inverted_fives_mul_four_le_conjugacy_class t hP
  change Nat.card V * 4 ≤ _ at h
  change 4 * Nat.card (fixedBy (Sylow 5 G) t) ≤ 4 * Nat.card U + _
  omega

end Erdos1160
