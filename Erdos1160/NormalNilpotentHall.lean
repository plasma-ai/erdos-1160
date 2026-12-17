module

public import Erdos1160.NormalAbelianHallCount
public import Erdos1160.OddNilpotentAut

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- A finite group has a normal nilpotent subgroup of order b. -/
def HasNormalNilpotent (b : ℕ) (G : FiniteGrp.{0}) : Prop :=
  HasNormalSubgroupWith (fun H => Group.IsNilpotent H) b G

/-- The count with a normal nilpotent odd Hall subgroup is bounded by the
kernel count, the complement count, and the bounded action count. -/
theorem normal_nilpotent_hall_classes_le {b : ℕ} (a : ℕ) (hb : Odd b) :
    gWith (HasNormalNilpotent b) (b * 2 ^ a) ≤
      gWith (fun H => Group.IsNilpotent H) b * (g (2 ^ a) * b ^ (2 * a)) := by
  rw [pow_mul]
  apply normal_hall_classes_le_of_sylow_order_bound (fun H => Group.IsNilpotent H) a hb
  intro N hN hNil S
  let : Group.IsNilpotent N := hNil
  have h := card_sylow_two_mulAut_odd_nilpotent_le (hN.symm ▸ hb) S
  rwa [hN] at h

/-- The count splits into the classes with and without a normal nilpotent
subgroup of the specified order. -/
theorem g_eq_normal_nilpotent_add_other (b n : ℕ) :
    g n = gWith (HasNormalNilpotent b) n + gWith (fun G => ¬ HasNormalNilpotent b G) n := by
  apply g_eq_gWith_add_gWith
  rintro G H ⟨e⟩ ⟨N, hNor, hNil, hN⟩
  let eN := e.subgroupMap N
  let : Group.IsNilpotent N := hNil
  exact ⟨N.map e.toMonoidHom, hNor.map e.toMonoidHom e.surjective,
    Group.nilpotent_of_mulEquiv eN, (Nat.card_congr eN.symm.toEquiv).trans hN⟩

end Erdos1160

/-- info: 'Erdos1160.normal_nilpotent_hall_classes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_nilpotent_hall_classes_le
