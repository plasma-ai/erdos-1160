module

public import Erdos1160.External.Burnside.ClassFunction
public import Erdos1160.KleinFusion
import all Erdos1160.SylowFourInvolutionFusion
import Mathlib.Tactic.Group

/-!
# The involutions above an element of a Klein four-group

The fiber over a noncentral involution consists of a single conjugacy
class. Its centralizer is the centralizer of the whole Sylow subgroup.
-/

@[expose] public section

open Subgroup
open scoped IsMulCommutative

namespace Erdos1160.Klein

variable {H : Type} [Group H] [Finite H] [Fact (Nat.Prime 2)]
variable {P : Sylow 2 H} {t a : P}

omit [Fact (Nat.Prime 2)] in
theorem centralizer_eq (h₂ : orderOf t = 2) (hP : Nat.card P = 4) (ht : t ≠ 1)
    (hc : t.val ∈ center H)
    (ha : a ≠ 1) (hat : a ≠ t) :
    centralizer ({a.val} : Set H) = centralizer (P : Set H) := by
  classical
  have hset : ({1, t, a, t * a} : Set P) = Set.univ := by
    have hta : t * a ≠ 1 := by
      intro h
      have hsq : t * t = 1 := by
        simpa only [h₂, pow_two] using pow_orderOf_eq_one t
      exact hat (mul_left_cancel (h.trans hsq.symm))
    apply Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
    rw [Set.ncard_univ, hP]
    simp [Set.ncard_insert_of_notMem, Ne.symm ht, Ne.symm ha, Ne.symm hat, Ne.symm hta,
      ht, ha]
  apply le_antisymm _ (centralizer_le (Set.singleton_subset_iff.mpr a.property))
  intro g hg
  have he := mem_centralizer_singleton_iff.mp hg
  have hd := mem_center_iff.mp hc g
  intro x hx
  have hx' : (⟨x, hx⟩ : P) ∈ ({1, t, a, t * a} : Set P) := hset.symm ▸ Set.mem_univ _
  rcases hx' with h | h | h | h
  all_goals rw [show x = _ from congrArg Subtype.val h]
  · simp
  · exact hd.symm
  · exact he.symm
  · change t.val * a.val * g = g * (t.val * a.val)
    rw [mul_assoc, ← he, ← mul_assoc, ← hd, mul_assoc]

abbrev Fiber (φ : H →* P) (a : P) := {x : H // orderOf x = 2 ∧ φ x = a}

theorem fiber_card (hP : Nat.card P = 4) (ho : ∀ x : P, x ≠ 1 → orderOf x = 2)
    (ht : t ≠ 1) (hc : t.val ∈ center H) (φ : H →* P) (hφ : ∀ x : P, φ x.val = x)
    (ha : a ≠ 1) (hat : a ≠ t) :
    Nat.card (Fiber φ a) = (centralizer (P : Set H)).index := by
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 2) hP
  have hinv (g x : H) : φ (MulAut.conj g x) = φ x := by
    simp [MulAut.conj_apply, mul_comm (φ g) (φ x)]
  have he : {x : H | orderOf x = 2 ∧ φ x = a} = (ConjClasses.mk a.val).carrier := by
    ext x
    rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj]
    constructor
    · rintro ⟨hx, hx'⟩
      obtain ⟨g, hg⟩ := exists_conj_mem_sylow_two_of_orderOf_eq_two P hx
      have h : (⟨MulAut.conj g x, hg⟩ : P) = a := by
        rw [← hφ (⟨_, hg⟩ : P), Subtype.coe_mk, hinv, hx']
      exact isConj_iff.mpr ⟨g, congrArg Subtype.val h⟩
    · intro h
      obtain ⟨g, hg⟩ := isConj_iff.mp h.symm
      change MulAut.conj g a.val = x at hg
      subst x
      rw [Set.mem_ofPred_eq, (MulAut.conj g).orderOf_eq, Subgroup.orderOf_coe, hinv, hφ]
      exact ⟨ho a ha, rfl⟩
  change Nat.card {x : H // x ∈ {x : H | orderOf x = 2 ∧ φ x = a}} = _
  rw [he]
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := centralizer (P : Set H)))
  rw [index_mul_card, ← centralizer_eq (ho t ht) hP ht hc ha hat,
    ConjClasses.nat_card_carrier_mul_card_centralizer]

end Erdos1160.Klein
