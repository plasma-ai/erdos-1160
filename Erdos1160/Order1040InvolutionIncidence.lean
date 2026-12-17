module

public import Erdos1160.Order1040InvolutionCentralizers
public import Erdos1160.Order1040NormalizerInvolutions

import Erdos1160.ConjugacyActionIncidence

/-!
# Conjugacy class counts for involutions at order 1040
-/

@[expose] public section

open Equiv MulAction Subgroup
open scoped Pointwise

namespace Erdos1160

private theorem order1040_centralizer_move {G : Type*} [Group G] {p : ℕ}
    (g t : G) (P : Sylow p G) :
    t ∈ centralizer (P : Set G) ↔ MulAut.conj g t ∈ centralizer ((g • P : Sylow p G) : Set G) := by
  rw [Sylow.coe_smul, mem_centralizer_iff, mem_centralizer_iff]
  constructor
  · intro h y hy
    obtain ⟨z, hz, rfl⟩ := hy
    change MulAut.conj g z * MulAut.conj g t = MulAut.conj g t * MulAut.conj g z
    simpa only [map_mul] using congrArg (MulAut.conj g) (h z hz)
  · intro h y hy
    apply (MulAut.conj g).injective
    simpa only [map_mul] using
      h (MulAut.conj g y) (Set.smul_mem_smul_set_iff.mpr hy)

private theorem order1040_normalizer_move {G : Type*} [Group G] {p : ℕ}
    (g t : G) (P : Sylow p G) :
    t ∈ normalizer (P : Set G) ↔ MulAut.conj g t ∈ normalizer ((g • P : Sylow p G) : Set G) := by
  rw [← Sylow.smul_eq_iff_mem_normalizer, ← Sylow.smul_eq_iff_mem_normalizer]
  have h : MulAut.conj g t • (g • P) = g • (t • P) := by
    simp only [MulAut.conj_apply, ← mul_smul, mul_assoc, inv_mul_cancel, mul_one]
  rw [h]
  exact ((MulAction.toPerm g).injective.eq_iff).symm

private theorem order1040_conj_orderOf {G : Type*} [Group G] {t x : G} (h : IsConj t x) :
    orderOf x = orderOf t := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  exact hg ▸ (MulAut.conj g).orderOf_eq t

variable {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]

/-- The number of class elements centralizing a fixed Sylow five subgroup,
multiplied by their centralizer order, is forty times the number of Sylow
five subgroups centralized by an element of that class. -/
theorem order1040_card_centralizing_class_mul_centralizer [Fact (Nat.Prime 5)]
    (hG : Nat.card G = 1040) (t : G) (P : Sylow 5 G) :
    Nat.card {x : G // IsConj t x ∧ x ∈ centralizer (P : Set G)} *
      Nat.card (centralizer ({t} : Set G)) =
    40 * Nat.card {Q : Sylow 5 G // t ∈ centralizer (Q : Set G)} := by
  have h := card_conjugate_relation_mul_card_centralizer
    (fun (x : G) (Q : Sylow 5 G) => x ∈ centralizer (Q : Set G)) order1040_centralizer_move t P
  rwa [P.stabilizer_eq_normalizer, order1040_simple_card_normalizer_five hG P, Nat.mul_comm _ 40] at h

/-- The noncentralizing part of a conjugacy class in a Sylow five normalizer
is determined by the involution's normalized and centralized Sylow counts. -/
theorem order1040_card_noncentralizing_class_mul_centralizer [Fact (Nat.Prime 5)]
    (hG : Nat.card G = 1040) {t : G} (ht : orderOf t = 2) (P : Sylow 5 G) :
    Nat.card {x : NoncentralizingNormalizerInvolution (P : Subgroup G) // IsConj t (x : G)} *
      Nat.card (centralizer ({t} : Set G)) =
    40 * (Nat.card (fixedBy (Sylow 5 G) t) -
      Nat.card {Q : Sylow 5 G // t ∈ centralizer (Q : Set G)}) := by
  classical
  let U : Set (Sylow 5 G) := {Q | t ∈ centralizer (Q : Set G)}
  let V : Set (Sylow 5 G) := {Q | t ∈ normalizer (Q : Set G) ∧ t ∉ centralizer (Q : Set G)}
  have hset : fixedBy (Sylow 5 G) t = U ∪ V := by
    ext Q
    rw [mem_fixedBy, Sylow.smul_eq_iff_mem_normalizer]
    constructor
    · intro hn
      by_cases hc : t ∈ centralizer (Q : Set G)
      · exact Or.inl hc
      · exact Or.inr ⟨hn, hc⟩
    · rintro (hc | hn)
      · exact centralizer_le_normalizer _ hc
      · exact hn.1
  have hDis : Disjoint U V := Set.disjoint_left.mpr (fun _ hu hv => hv.2 hu)
  have hcard : Nat.card (fixedBy (Sylow 5 G) t) = Nat.card U + Nat.card V := by
    rw [hset, Nat.card_coe_set_eq, Set.ncard_union_eq hDis, ← Nat.card_coe_set_eq,
      ← Nat.card_coe_set_eq]
  have hV : Nat.card V = Nat.card (fixedBy (Sylow 5 G) t) - Nat.card U := by omega
  let R (x : G) (Q : Sylow 5 G) := x ∈ normalizer (Q : Set G) ∧ x ∉ centralizer (Q : Set G)
  have hR (g x : G) (Q : Sylow 5 G) : R x Q ↔ R (MulAut.conj g x) (g • Q) :=
    and_congr (order1040_normalizer_move g x Q) (not_congr (order1040_centralizer_move g x Q))
  let e : {x : G // IsConj t x ∧ R x P} ≃
      {x : NoncentralizingNormalizerInvolution (P : Subgroup G) // IsConj t (x : G)} :=
    { toFun := fun x => ⟨⟨x.val, (order1040_conj_orderOf x.property.1).trans ht, x.property.2⟩,
        x.property.1⟩
      invFun := fun x => ⟨x.val.val, x.property, x.val.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := card_conjugate_relation_mul_card_centralizer R hR t P
  rw [Nat.card_congr e, P.stabilizer_eq_normalizer, order1040_simple_card_normalizer_five hG P] at h
  change _ = Nat.card V * 40 at h
  rwa [hV, Nat.mul_comm _ 40] at h

/-- An involution in a Sylow thirteen normalizer has centralizer of order eight. -/
theorem order1040_simple_sylow_thirteen_normalizer_involution_centralizer
    [Fact (Nat.Prime 5)] [Fact (Nat.Prime 13)] (hG : Nat.card G = 1040)
    (P : Sylow 13 G) {t : G} (ht : orderOf t = 2) (htP : t ∈ normalizer (P : Set G)) :
    Nat.card (centralizer ({t} : Set G)) = 8 := by
  classical
  let A : Set G := {x | IsConj t x ∧ x ∈ normalizer (P : Set G)}
  let C := centralizer ({t} : Set G)
  have h := card_conjugate_relation_mul_card_centralizer
    (fun (x : G) (Q : Sylow 13 G) => x ∈ normalizer (Q : Set G)) order1040_normalizer_move t P
  have hfix : {Q : Sylow 13 G | t ∈ normalizer (Q : Set G)} = fixedBy (Sylow 13 G) t :=
    Set.ext fun _ => Sylow.smul_eq_iff_mem_normalizer.symm
  change Nat.card A * Nat.card C = Nat.card {Q : Sylow 13 G | t ∈ normalizer (Q : Set G)} *
    Nat.card (stabilizer G P) at h
  rw [hfix, order1040_simple_card_fixedBy_sylow_thirteen hG ht P htP,
    P.stabilizer_eq_normalizer, order1040_simple_card_normalizer_thirteen hG P] at h
  have hP := (sylowThirteen_card_index_of_order1040 hG P).1
  have hDis : Disjoint A (P : Set G) := Set.disjoint_left.mpr (fun x hx hxP => by
    have hd := (P : Subgroup G).orderOf_dvd_natCard hxP
    rw [order1040_conj_orderOf hx.1, ht, hP] at hd
    exact (by decide : ¬ 2 ∣ 13) hd)
  have hsub : A ∪ (P : Set G) ⊆ (normalizer (P : Set G) : Set G) := by
    rintro x (hx | hx)
    · exact hx.2
    · exact le_normalizer hx
  have hle := Set.ncard_le_ncard hsub
  rw [Set.ncard_union_eq hDis, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq] at hle
  change Nat.card A + Nat.card P ≤ Nat.card (normalizer (P : Set G)) at hle
  rw [hP, order1040_simple_card_normalizer_thirteen hG P] at hle
  have hA : Nat.card A ≤ 13 := by omega
  have hC104 : Nat.card C ∣ 104 :=
    ⟨Nat.card A, ((Nat.mul_comm (Nat.card C) (Nat.card A)).trans h).symm⟩
  have hC16 : Nat.card C ∣ 16 := by
    rcases order1040_simple_involution_centralizer_cases hG ht with hcases | hcases
    · exact hcases.1
    · exact ((by decide : ¬ 5 ∣ 104) (hcases.1.trans hC104)).elim
  have hC8 : Nat.card C ∣ 8 := Nat.dvd_gcd hC16 hC104
  have hupper := Nat.le_of_dvd (by decide : 0 < 8) hC8
  have hlower := Nat.mul_le_mul_right (Nat.card C) hA
  rw [h] at hlower
  change 104 ≤ 13 * Nat.card (centralizer ({t} : Set G)) at hlower
  change Nat.card (centralizer ({t} : Set G)) ≤ 8 at hupper
  omega

end Erdos1160

/-- info: 'Erdos1160.order1040_card_noncentralizing_class_mul_centralizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1040_card_noncentralizing_class_mul_centralizer

/-- info: 'Erdos1160.order1040_simple_sylow_thirteen_normalizer_involution_centralizer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1040_simple_sylow_thirteen_normalizer_involution_centralizer
