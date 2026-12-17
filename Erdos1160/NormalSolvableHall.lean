module

public import Erdos1160.NormalAbelianHallCount
public import Erdos1160.SolvableOddAutomorphism

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- A finite group has a normal solvable subgroup of order b. -/
def HasNormalSolvable (b : ℕ) (G : FiniteGrp.{0}) : Prop :=
  HasNormalSubgroupWith (fun H => Group.IsSolvable H) b G

/-- The count with a normal solvable odd Hall subgroup is bounded by the
kernel count, the complement count, and the bounded action count. -/
theorem normal_solvable_hall_classes_le {b : ℕ} (a : ℕ) (hb : Odd b) :
    gWith (HasNormalSolvable b) (b * 2 ^ a) ≤
      gWith (fun H => Group.IsSolvable H) b * (g (2 ^ a) * b ^ (2 * a)) := by
  rw [pow_mul]
  apply normal_hall_classes_le_of_sylow_order_bound (fun H => Group.IsSolvable H) a hb
  intro N hN hSolv S
  let : Group.IsSolvable N := hSolv
  have h := card_sylow_two_mulAut_odd_solvable_le (hN.symm ▸ hb) S
  rwa [hN] at h

/-- The count splits into classes with and without a normal solvable
subgroup of the specified order. -/
theorem g_eq_normal_solvable_add_other (b n : ℕ) :
    g n = gWith (HasNormalSolvable b) n + gWith (fun G => ¬ HasNormalSolvable b G) n := by
  apply g_eq_gWith_add_gWith
  rintro G H ⟨e⟩ ⟨N, hNor, hSolv, hN⟩
  let eN := e.subgroupMap N
  let : Group.IsSolvable N := hSolv
  exact ⟨N.map e.toMonoidHom, hNor.map e.toMonoidHom e.surjective,
    Group.isSolvable_of_surjective (f := eN.toMonoidHom) eN.surjective, (Nat.card_congr eN.symm.toEquiv).trans hN⟩

end Erdos1160

/-- info: 'Erdos1160.normal_solvable_hall_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_solvable_hall_classes_le
