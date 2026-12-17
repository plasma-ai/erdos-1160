module

public import Mathlib.GroupTheory.Nilpotent

/-!
# Prime divisors of normal nilpotent subgroups
-/

@[expose] public section

namespace Erdos1160

/-- A prime divisor of the order of a normal nilpotent subgroup gives a
nontrivial normal subgroup of prime-power order in the ambient group. -/
theorem exists_normal_pgroup_le_of_dvd_card_normal_nilpotent
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (R : Subgroup G) [R.Normal] [Group.IsNilpotent R] (hp : p ∣ Nat.card R) :
    ∃ P : Subgroup G, P ≤ R ∧ P ≠ ⊥ ∧ P.Normal ∧ IsPGroup p P := by
  let S : Sylow p R := Classical.arbitrary _
  let : (S : Subgroup R).Characteristic := S.characteristic_of_normal inferInstance
  exact ⟨S.map R.subtype, Subgroup.map_subtype_le _,
    fun hb => S.ne_bot_of_dvd_card hp
      ((Subgroup.map_eq_bot_iff_of_injective (S : Subgroup R) R.subtype_injective).mp hb),
    inferInstance, S.isPGroup'.map R.subtype⟩

/-- If all normal subgroups of prime-power order are trivial, the prime
does not divide the order of any normal nilpotent subgroup. -/
theorem not_dvd_card_normal_nilpotent_of_normal_pgroup_eq_bot
    {G : Type*} [Group G] [Finite G] {p : ℕ} [Fact p.Prime]
    (R : Subgroup G) [R.Normal] [Group.IsNilpotent R]
    (htrivial : ∀ P : Subgroup G, P.Normal → IsPGroup p P → P = ⊥) :
    ¬ p ∣ Nat.card R := by
  intro hp
  obtain ⟨P, _, hne, hnormal, hpgroup⟩ :=
    exists_normal_pgroup_le_of_dvd_card_normal_nilpotent R hp
  exact hne (htrivial P hnormal hpgroup)

end Erdos1160

/-- info: 'Erdos1160.not_dvd_card_normal_nilpotent_of_normal_pgroup_eq_bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.not_dvd_card_normal_nilpotent_of_normal_pgroup_eq_bot
