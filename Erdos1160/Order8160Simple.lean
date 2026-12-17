module

public import Erdos1160.Order8160CharacterColumns
public import Erdos1160.Order8160SylowSeventeen

/-!
# Exclusion of a simple group of order 8160
-/

@[expose] public section

open Subgroup

namespace Erdos1160

/-- No finite group of order 8160 is simple. -/
theorem not_isSimpleGroup_of_order8160 (G : FiniteGrp.{0}) (hG : Nat.card G = 8160) :
    ¬ IsSimpleGroup G := by
  intro hs
  let : IsSimpleGroup G := hs
  have hn : ¬ Group.IsSolvable G := by
    intro hsol
    have hcomm := IsSimpleGroup.comm_iff_isSolvable.mpr hsol
    let : Fact (Nat.Prime 17) := ⟨by decide⟩
    let P : Sylow 17 G := default
    have hP : Nat.card P = 17 := (sylow_card_index_of_card_eq_prime_pow_mul P
      (a := 1) (k := 480) hG (by decide)).1
    let : P.toSubgroup.Normal := normal_of_le_center (fun x _ => mem_center_iff.mpr fun g => hcomm g x)
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup with he | he
    · change Nat.card P.toSubgroup = 17 at hP
      rw [he, card_bot] at hP
      omega
    · change Nat.card P.toSubgroup = 17 at hP
      rw [he, card_top, hG] at hP
      omega
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨x, z, hx, hz, hcos, hcent, hfusion⟩ := exists_order8160_quartic_fusion G hG hn
  exact false_of_order8160_quartic_fusion hG x z hx hz hcos hcent hfusion

/-- The full-order simple contribution at 8160 vanishes. -/
theorem gWith_order8160_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 8160 = 0 := by
  have he : {G : FiniteGrp.{0} | Nat.card G = 8160 ∧ IsSimpleGroup G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hs⟩
    exact not_isSimpleGroup_of_order8160 G hG hs
  simp [gWith, he]

end Erdos1160

/-- info: 'Erdos1160.gWith_order8160_simple_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order8160_simple_eq_zero
