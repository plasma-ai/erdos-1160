module

public import Erdos1160.OddCoreFaithfulConjugation
public import Mathlib.Data.Nat.Log
import Erdos1160.SolvableOddAutomorphism
import Erdos1160.SylowCore
import Mathlib.Algebra.Order.Ring.Canonical

/-!
# The binary exponent of a solvable group with trivial Sylow two-core
-/

@[expose] public section

namespace Erdos1160

/-- In the absence of nontrivial normal binary subgroups, a Sylow two-subgroup
acts faithfully on a normal subgroup of odd order. The square of the odd part
then bounds its order. -/
theorem sylow_two_exponent_le_log_sq_of_solvable_coreFree
    {Q : Type*} [Group Q] [Finite Q] [Group.IsSolvable Q]
    {u q : ℕ} (hQ : Nat.card Q = 2 ^ u * q) (hq : Odd q)
    (hcore : ∀ P : Sylow 2 Q, P.normalCore = ⊥) : u ≤ Nat.log 2 (q ^ 2) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 Q := default
  have hnormal (D : Subgroup Q) (hD : D.Normal) (hDp : IsPGroup 2 D) : D = ⊥ := by
    let : D.Normal := hD
    have hle : D ≤ P.normalCore := Subgroup.normal_le_normalCore.mpr (hDp.le_sylow_of_normal P)
    exact le_bot_iff.mp (hcore P ▸ hle)
  obtain ⟨H, hH, hHodd, hfaith⟩ := exists_normal_odd_subgroup_faithful_binary_conjugation hnormal
  let : H.Normal := hH
  let : Finite (MulAut H) :=
    Finite.of_injective (fun a : MulAut H => (a : H → H)) DFunLike.coe_injective
  have hHq : Nat.card H ∣ q :=
    ((Nat.coprime_two_right.mpr hHodd).pow_right u).dvd_of_dvd_mul_left
      (hQ ▸ H.card_subgroup_dvd_card)
  have hP : Nat.card P = 2 ^ u :=
    (sylow_card_index_of_card_eq_prime_pow_mul P hQ hq.not_two_dvd_nat).1
  let f := (MulAut.conjNormal (H := H)).comp (P : Subgroup Q).subtype
  have hf : Function.Injective f := hfaith P P.isPGroup'
  have hfp : IsPGroup 2 f.range := P.isPGroup'.of_surjective f.rangeRestrict f.rangeRestrict_surjective
  obtain ⟨T, hT⟩ := hfp.exists_le_sylow
  apply Nat.le_log_of_pow_le (by decide : 1 < (2 : ℕ))
  calc
    2 ^ u = Nat.card P := hP.symm
    _ = Nat.card f.range := Nat.card_congr (MonoidHom.ofInjective hf).toEquiv
    _ ≤ Nat.card T := Subgroup.card_le_of_le hT
    _ ≤ Nat.card H ^ 2 := card_sylow_two_mulAut_odd_solvable_le hHodd T
    _ ≤ q ^ 2 := Nat.pow_le_pow_left (Nat.le_of_dvd hq.pos hHq) _

end Erdos1160

/-- info: 'Erdos1160.sylow_two_exponent_le_log_sq_of_solvable_coreFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sylow_two_exponent_le_log_sq_of_solvable_coreFree
