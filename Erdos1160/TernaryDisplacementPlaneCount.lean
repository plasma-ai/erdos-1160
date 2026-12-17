module

public import Erdos1160.DihedralBinaryKernelCount
public import Erdos1160.FrattiniCoordinates
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
import all Erdos1160.FrattiniSquareParent
import Erdos1160.GroupExtensionRank
import Erdos1160.NormalThreeRankCount

/-! # Action counts for the two one-plane displacement groups -/

@[expose] public section

namespace Erdos1160

open Subgroup

private theorem rank_dihedral_three_le_two : Group.rank (DihedralGroup 3) ≤ 2 := by
  let g : Fin 2 → DihedralGroup 3 := ![DihedralGroup.r 1, DihedralGroup.sr 0]
  let H := closure (Set.range g)
  have hr : DihedralGroup.r 1 ∈ H := subset_closure ⟨0, rfl⟩
  have hs : DihedralGroup.sr 0 ∈ H := subset_closure ⟨1, rfl⟩
  have ha (i : ZMod 3) : DihedralGroup.r i ∈ H := by
    simpa only [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val] using H.pow_mem hr i.val
  have hgen : H = ⊤ := by
    apply eq_top_iff.mpr
    rintro (i | i) _
    · exact ha i
    · simpa only [DihedralGroup.sr_mul_r, zero_add] using H.mul_mem hs (ha i)
  simpa only [Nat.card_fin] using rank_le_of_closure_range_eq_top g hgen

private theorem rank_quaternion_two_le_two : Group.rank (QuaternionGroup 2) ≤ 2 := by
  let g : Fin 2 → QuaternionGroup 2 := ![QuaternionGroup.a 1, QuaternionGroup.xa 0]
  let H := closure (Set.range g)
  have hr : QuaternionGroup.a 1 ∈ H := subset_closure ⟨0, rfl⟩
  have hs : QuaternionGroup.xa 0 ∈ H := subset_closure ⟨1, rfl⟩
  have ha (i : ZMod 4) : QuaternionGroup.a i ∈ H := by
    simpa only [QuaternionGroup.a_one_pow, ZMod.natCast_zmod_val] using H.pow_mem hr i.val
  have hgen : H = ⊤ := by
    apply eq_top_iff.mpr
    rintro (i | i) _
    · exact ha i
    · simpa only [QuaternionGroup.xa_mul_a, zero_add] using H.mul_mem hs (ha i)
  simpa only [Nat.card_fin] using rank_le_of_closure_range_eq_top g hgen

/-- The elementary abelian one-plane model has trivial Frattini subgroup. -/
theorem card_frattini_binary_two_coordinates :
    Nat.card (frattini (Multiplicative (Fin 2 → ZMod 2))) = 1 := by
  let M := Multiplicative (Fin 2 → ZMod 2)
  have hcard : Nat.card M = 2 ^ 2 := by
    change Nat.card (Fin 2 → ZMod 2) = _
    rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]
  have hM : IsPGroup 2 M := IsPGroup.of_card hcard
  have hquot := card_frattini_quotient_two_pow_rank hM
  rw [rank_binary_coordinates] at hquot
  have h := (frattini M).card_mul_index
  rw [index_eq_card, hquot, hcard] at h
  change Nat.card (frattini M) * 4 = 4 at h
  change Nat.card (frattini M) = 1
  omega

/-- The quaternion one-plane model has Frattini subgroup of order at most two. -/
theorem card_frattini_quaternion_two_le :
    Nat.card (frattini (QuaternionGroup 2)) ≤ 2 := by
  let Q := QuaternionGroup 2
  have hcard : Nat.card Q = 2 ^ 3 := by
    rw [Nat.card_eq_fintype_card, QuaternionGroup.card]
    decide
  have hQ : IsPGroup 2 Q := IsPGroup.of_card hcard
  let s : Q := QuaternionGroup.a 2
  have hs : s ^ 2 = 1 := by decide +kernel
  have hsq : ∀ x : Q, x ^ 2 = 1 ∨ x ^ 2 = s := by decide +kernel
  have hle : frattini Q ≤ zpowers s := by
    rw [frattini_eq_square_closure hQ]
    apply (closure_le _).mpr
    rintro _ ⟨x, rfl⟩
    change x ^ 2 ∈ zpowers s
    rcases hsq x with h | h
    · rw [h]
      exact (zpowers s).one_mem
    · rw [h]
      exact mem_zpowers s
  exact (Nat.card_le_card_of_injective (inclusion hle) (inclusion_injective hle)).trans
    ((Nat.card_zpowers s).trans_le (orderOf_le_of_pow_eq_one (by decide) hs))

/-- Each one-plane displacement model allows at most 4096 actions of the
dihedral group of order six. -/
theorem card_hom_dihedral_three_mulAut_le_of_plane_model {M : Type*} [Group M] [Finite M]
    (h : Nonempty (M ≃* Multiplicative (Fin 2 → ZMod 2)) ∨ Nonempty (M ≃* QuaternionGroup 2)) :
    Nat.card (DihedralGroup 3 →* MulAut M) ≤ 4096 := by
  have hM : Nat.card M ≤ 8 ∧ Group.rank M ≤ 2 := by
    rcases h with h | h
    · obtain ⟨e⟩ := h
      have hc := Nat.card_congr e.toEquiv
      change Nat.card M = Nat.card (Fin 2 → ZMod 2) at hc
      rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod] at hc
      exact ⟨hc.le.trans (by decide), ((Group.rank_congr e).trans (rank_binary_coordinates 2)).le⟩
    · obtain ⟨e⟩ := h
      have hc := Nat.card_congr e.toEquiv
      rw [Nat.card_eq_fintype_card (α := QuaternionGroup 2), QuaternionGroup.card] at hc
      exact ⟨hc.le, (Group.rank_congr e).le.trans rank_quaternion_two_le_two⟩
  have hAut : Nat.card (MulAut M) ≤ 64 := by
    calc
      Nat.card (MulAut M) ≤ Nat.card M ^ Group.rank M := card_mulAut_le_card_pow_rank M
      _ ≤ 8 ^ Group.rank M := Nat.pow_le_pow_left hM.1 _
      _ ≤ 8 ^ 2 := Nat.pow_le_pow_right (by decide) hM.2
      _ = 64 := by decide
  calc
    Nat.card (DihedralGroup 3 →* MulAut M) ≤ Nat.card (MulAut M) ^ Group.rank (DihedralGroup 3) :=
      card_monoidHom_le_card_pow_rank _ _
    _ ≤ 64 ^ Group.rank (DihedralGroup 3) := Nat.pow_le_pow_left hAut _
    _ ≤ 64 ^ 2 := Nat.pow_le_pow_right (by decide) rank_dihedral_three_le_two
    _ = 4096 := by decide

end Erdos1160

/-- info: 'Erdos1160.card_frattini_binary_two_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_frattini_binary_two_coordinates

/-- info: 'Erdos1160.card_frattini_quaternion_two_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_frattini_quaternion_two_le

/-- info: 'Erdos1160.card_hom_dihedral_three_mulAut_le_of_plane_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_hom_dihedral_three_mulAut_le_of_plane_model
