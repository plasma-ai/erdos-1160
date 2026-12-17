module

public import Erdos1160.SylowCore
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# A noncyclic subgroup of order p squared from a small faithful action

Choose a central element of order p in a Sylow subgroup. At a point
moved by this element, the Sylow stabilizer is nontrivial whenever
there are fewer points than elements in the Sylow subgroup.
-/

@[expose] public section

open Subgroup MulAction

namespace Erdos1160.CharacterRows

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Finite G]

private theorem prime_element {H : Type} [Group H] [Finite H] (h : IsPGroup p H)
    (hsize : 1 < Nat.card H) : ∃ z : H, orderOf z = p := by
  obtain ⟨k, hk⟩ := h.exists_card_eq
  apply exists_prime_orderOf_dvd_card'
  cases k with
  | zero => simp [hk] at hsize
  | succ k => rw [hk, pow_succ]; exact dvd_mul_left p (p ^ k)

theorem small_action_plane {X : Type} [Finite X] [MulAction G X] (P : Sylow p G)
    (hinj : Function.Injective (MulAction.toPermHom G X)) (hsmall : Nat.card X < Nat.card P)
    (hpos : 1 < Nat.card P) :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (f : H →* G),
      Nat.card H = p ^ 2 ∧ (∀ a, f a ^ p = 1) ∧ ∀ a, f a = 1 → a = 1 := by
  classical
  let : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp hpos
  let Z := center P
  let : Nontrivial Z := P.isPGroup'.center_nontrivial
  obtain ⟨z, hz⟩ := prime_element (P.isPGroup'.to_subgroup Z) Finite.one_lt_card
  have hz' : orderOf z.val = p := (orderOf_coe z).trans hz
  obtain ⟨b, hb⟩ : ∃ b : X, z.val • b ≠ b := by
    by_contra! h
    have he : (z.val : G) = 1 := by
      apply hinj
      rw [map_one]
      exact Equiv.ext h
    have hh : z.val = 1 := Subtype.ext he
    rw [hh, orderOf_one] at hz'
    exact (Fact.out : p.Prime).ne_one hz'.symm
  let S := stabilizer P b
  have hs : 1 < Nat.card S := by
    let : Fintype P := Fintype.ofFinite _
    let : Fintype (orbit P b) := Fintype.ofFinite _
    let : Fintype S := Fintype.ofFinite _
    have hcard : Nat.card (orbit P b) * Nat.card S = Nat.card P := by
      simp only [Nat.card_eq_fintype_card]
      exact card_orbit_mul_card_stabilizer_eq_card_group P b
    have hlt := (Nat.card_le_card_of_injective (Subtype.val : orbit P b → X)
      Subtype.val_injective).trans_lt hsmall
    by_contra! hle
    rw [le_antisymm hle Nat.card_pos, mul_one] at hcard
    exact hlt.ne hcard
  obtain ⟨x, hx⟩ := prime_element (P.isPGroup'.to_subgroup S) hs
  let A := zpowers z.val
  let B := zpowers x.val
  have hA : Nat.card A = p := (Nat.card_zpowers z.val).trans hz'
  have hB : Nat.card B = p := (Nat.card_zpowers x.val).trans ((orderOf_coe x).trans hx)
  have hcen : A ≤ center P := zpowers_le.mpr z.property
  have hfix : B ≤ S := zpowers_le.mpr x.property
  have hcomm (a : A) (b : B) : Commute b.val a.val := mem_center_iff.mp (hcen a.property) _
  let f : A × B →* P :=
    { toFun := fun ab => ab.1.val * ab.2.val
      map_one' := one_mul _
      map_mul' := by
        intro a b
        change a.1.val * b.1.val * (a.2.val * b.2.val) =
          a.1.val * a.2.val * (b.1.val * b.2.val)
        rw [mul_assoc, mul_assoc, ← mul_assoc b.1.val, (hcomm b.1 a.2).symm.eq, mul_assoc] }
  refine ⟨A × B, inferInstance, inferInstance, P.toSubgroup.subtype.comp f,
    by rw [Nat.card_prod, hA, hB, sq], ?_, ?_⟩
  · rintro ⟨a, d⟩
    rw [← map_pow]
    have ha : a ^ p = 1 := orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_natCard a).trans (dvd_of_eq hA))
    have hd : d ^ p = 1 := orderOf_dvd_iff_pow_eq_one.mp
      ((orderOf_dvd_natCard d).trans (dvd_of_eq hB))
    rw [Prod.pow_mk, ha, hd]
    exact map_one _
  · rintro ⟨a, d⟩ he
    have h : a.val * d.val = 1 := Subtype.ext he
    have ha : a = 1 := by
      by_contra hn
      have hm : a.val ∈ S := by
        rw [eq_inv_of_mul_eq_one_left h]
        exact S.inv_mem (hfix d.property)
      obtain ⟨j, hj⟩ := mem_zpowers_iff.mp
        (mem_zpowers_of_prime_card hA (g' := (⟨z.val, mem_zpowers _⟩ : A)) hn)
      apply hb
      apply mem_stabilizer_iff.mp
      rw [← show (a.val ^ j) = z.val from congrArg Subtype.val hj]
      exact S.zpow_mem hm _
    subst a
    rw [coe_one, one_mul] at h
    exact Prod.ext rfl (Subtype.ext h)

end Erdos1160.CharacterRows
