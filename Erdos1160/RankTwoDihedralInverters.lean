module

public import Erdos1160.DihedralExactFixedRotationCount
public import Erdos1160.FrattiniImageSylowThree

/-!
# Inverters of a rotation with a generating pair

When a generator and its rotation generate the kernel, the value on
that generator determines a reflection action.
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- A reflection inverting a rotation is determined by its value on an
element whose rotation orbit generates the kernel. -/
theorem card_frattini_inverters_le_of_rotating_pair {N : Type*} [Group N] [Finite N]
    (a : MulAut N) (x : N) (hgen : closure ({x, a x} : Set N) = ⊤) :
    Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧
      b * a = a⁻¹ * b} ≤ Nat.card N := by
  let B := {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧
    b * a = a⁻¹ * b}
  let eval (b : B) : N := b.val x
  have hinj : Function.Injective eval := by
    intro b b' h
    have hfirst : b.val x = b'.val x := h
    have hsecond : b.val (a x) = b'.val (a x) := by
      have hb : b.val (a x) = (a⁻¹) (b.val x) := DFunLike.congr_fun b.property.2 x
      have hb' : b'.val (a x) = (a⁻¹) (b'.val x) := DFunLike.congr_fun b'.property.2 x
      exact hb.trans ((congrArg (fun n : N => (a⁻¹ : MulAut N) n) hfirst).trans hb'.symm)
    apply Subtype.ext
    apply MulEquiv.toMonoidHom_injective
    apply MonoidHom.eq_of_eqOn_dense hgen
    intro y hy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact hfirst
    · exact hsecond
  exact Nat.card_le_card_of_injective eval hinj

/-- A rank-two order-256 kernel with a rotating generating pair for every
order-three automorphism contributes at most 256 classes per fixed
element of the rotation. -/
theorem gWith_exactFixed_dihedral_rank_two_le_of_rotating_pair
    (N : Type) [Group N] [Finite N] (hN : Nat.card N = 256) (hr : Group.rank N = 2)
    (F : ℕ) (hF : F < 256)
    (hpair : ∀ a : MulAut N, orderOf a = 3 → ∃ x : N, closure ({x, a x} : Set N) = ⊤) :
    gWith (HasExactFixedDihedralRotation N F) 1536 ≤ 256 * F := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 (frattiniQuotientMulAut N).range := Classical.choice inferInstance
  have hN' : Nat.card N = 2 ^ 8 := hN
  have hdiv := card_sylow_three_frattini_image_dvd_gl_three_part (IsPGroup.of_card hN') P
  rw [hr, show (Higman.glCard 2).factorization 3 = 1 by decide +kernel] at hdiv
  have hcard : Nat.card P ≤ 3 := Nat.le_of_dvd (by decide) hdiv
  have hP : (Nat.card P - 1) / 2 ≤ 1 := by omega
  have h := gWith_exactFixed_dihedral_rotation_le N (n := 8) (B := 256)
    hN' hF P hP (fun a ha _ => by
      obtain ⟨x, hx⟩ := hpair a ha
      exact (card_frattini_inverters_le_of_rotating_pair a x hx).trans_eq hN)
  simpa only [hN, one_mul] using h

end Erdos1160

/-- info: 'Erdos1160.card_frattini_inverters_le_of_rotating_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_frattini_inverters_le_of_rotating_pair

/-- info: 'Erdos1160.gWith_exactFixed_dihedral_rank_two_le_of_rotating_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_exactFixed_dihedral_rank_two_le_of_rotating_pair
