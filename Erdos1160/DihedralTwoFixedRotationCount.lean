module

public import Erdos1160.DihedralBoundedFixedRotationCount

/-!
# Counting dihedral lifts with two rotation-fixed elements

Normalize the rotation up to conjugation and inversion, then count the
possible reflection actions and squares in each resulting family.
-/

@[expose] public section

open CategoryTheory GroupExtension

namespace Erdos1160

/-- A normalized dihedral lift whose rotation fixes two elements of the kernel. -/
def HasTwoFixedDihedralRotation (N : Type) [Group N] (E : FiniteGrp.{0}) : Prop :=
  ∃ S : GroupExtension N E (DihedralGroup 3), ∃ d : S.DihedralLifts,
    Nat.card {x : N // S.conjAct d.rotation x = x} = 2

/-- The selected rotation representatives and the Frattini reflection bound
count normalized dihedral extensions with two fixed points. -/
theorem gWith_two_fixed_dihedral_rotation_le (N : Type) [Group N] [Finite N]
    {n B C : ℕ} (hN : Nat.card N = 2 ^ n) (hn : 1 < n) [Fact (Nat.Prime 3)]
    (P : Sylow 3 (frattiniQuotientMulAut N).range)
    (hP : (Nat.card P - 1) / 2 ≤ C)
    (hB : ∀ a : MulAut N, orderOf a = 3 → Nat.card {x : N // a x = x} = 2 →
      Nat.card {b : MulAut N // (frattiniQuotientMulAut N b) ^ 2 = 1 ∧ b * a = a⁻¹ * b} ≤ B) :
    gWith (HasTwoFixedDihedralRotation N) (Nat.card N * 6) ≤ C * (B * 2) :=
  gWith_dihedral_rotation_le_of_fixed_count N hN (Nat.lt_two_pow_self.trans_le' hn)
    (R := (· = 2)) (fun _ h => h.le) P hP hB

/--
info: 'Erdos1160.gWith_two_fixed_dihedral_rotation_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gWith_two_fixed_dihedral_rotation_le

end Erdos1160
