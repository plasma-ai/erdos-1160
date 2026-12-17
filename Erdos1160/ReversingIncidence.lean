module

public import Erdos1160.ComplementPairs
import Erdos1160.ConjugacyActionIncidence

/-!
# Counting conjugates that invert a Sylow subgroup

The number of inverters in a class times the centralizer order
is a multiple of the Sylow normalizer order. The quotient counts
the Sylow subgroups inverted by one representative of the class.
-/

@[expose] public section

open Subgroup

namespace Erdos1160.CharacterRows

variable {p : ℕ} {G : Type} [Group G]

private theorem inverts_move (g a : G) (P : Sylow p G) :
    (∀ x ∈ P, MulAut.conj a x = x⁻¹) ↔
      ∀ y ∈ g • P, MulAut.conj (MulAut.conj g a) y = y⁻¹ := by
  have he (x : G) : MulAut.conj (MulAut.conj g a) (MulAut.conj g x) =
      MulAut.conj g (MulAut.conj a x) := by
    simp only [MulAut.conj_apply]
    group
  constructor
  · intro h y hy
    change y ∈ ((g • P : Sylow p G) : Set G) at hy
    rw [Sylow.coe_smul] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    change MulAut.conj _ (MulAut.conj g x) = (MulAut.conj g x)⁻¹
    rw [he, h x hx, map_inv]
  · intro h x hx
    have hm : MulAut.conj g x ∈ ((g • P : Sylow p G) : Set G) := by
      rw [Sylow.coe_smul]
      exact ⟨x, hx, rfl⟩
    apply (MulAut.conj g).injective
    rw [← he, h _ hm, map_inv]

theorem reversing_incidence [Finite G] [Fact p.Prime] (P : Sylow p G) (t : G) (ht : t ≠ 1) :
    let w := Nat.card (reversingClass P.toSubgroup t)
    let c := Nat.card (centralizer ({t} : Set G))
    let n := Nat.card (normalizer (P : Set G))
    n ∣ w * c ∧ w * c < n * c := by
  classical
  let R := reversingClass P.toSubgroup t
  let N := normalizer (P : Set G)
  have hs : R ⊂ (N : Set G) := by
    constructor
    · intro y hy
      apply mem_set_normalizer_iff.mpr
      intro x
      change x ∈ P ↔ MulAut.conj y x ∈ P
      constructor
      · intro h
        rw [hy.2 x h]
        exact P.toSubgroup.inv_mem h
      · intro h
        have hm := P.toSubgroup.inv_mem h
        have he := hy.2 _ hm
        rw [inv_inv] at he
        exact (MulAut.conj y).injective he ▸ hm
    · intro h
      have h1 := (h N.one_mem).1
      exact ht (isConj_one_left.mp (ConjClasses.mk_eq_mk_iff_isConj.mp
        (ConjClasses.mem_carrier_iff_mk_eq.mp h1)).symm)
  have hlt : Nat.card R < Nat.card N := by
    change Nat.card R < Nat.card (N : Set G)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_lt_ncard hs
  have h := card_conjugate_relation_mul_card_centralizer
    (fun (y : G) (Q : Sylow p G) => ∀ x ∈ Q, MulAut.conj y x = x⁻¹) inverts_move t P
  rw [P.stabilizer_eq_normalizer] at h
  have he : R = {y : G | IsConj t y ∧ ∀ x ∈ P, MulAut.conj y x = x⁻¹} := by
    ext y
    simp only [R, reversingClass, Set.mem_ofPred_eq, ConjClasses.mem_carrier_iff_mk_eq,
      ConjClasses.mk_eq_mk_iff_isConj]
    exact and_congr ⟨IsConj.symm, IsConj.symm⟩ Iff.rfl
  refine ⟨?_, Nat.mul_lt_mul_of_pos_right hlt Nat.card_pos⟩
  change Nat.card N ∣ Nat.card R * _
  rw [he]
  exact dvd_of_mul_left_eq _ h.symm

end Erdos1160.CharacterRows
