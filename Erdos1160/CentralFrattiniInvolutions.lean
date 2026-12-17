module

public import Erdos1160.CentralPrimeSubgroup
public import Mathlib.GroupTheory.Frattini

/-!
# Central involutions in the Frattini subgroup

The central elements of square one in the Frattini subgroup form a
characteristic elementary abelian subgroup. It is nontrivial when the
Frattini subgroup of a finite 2-group is nontrivial.
-/

@[expose] public section

namespace Erdos1160

variable (P : Type*) [Group P]

/-- The central elements of square one in the Frattini subgroup. -/
def centralFrattiniInvolutions : Subgroup P where
  carrier := {z | z ∈ Subgroup.center P ∧ z ∈ frattini P ∧ z ^ 2 = 1}
  one_mem' := ⟨(Subgroup.center P).one_mem, (frattini P).one_mem, one_pow 2⟩
  mul_mem' {x y} hx hy := by
    refine ⟨(Subgroup.center P).mul_mem hx.1 hy.1, (frattini P).mul_mem hx.2.1 hy.2.1, ?_⟩
    have hc : Commute x y := Subgroup.mem_center_iff.mp hy.1 x
    rw [hc.mul_pow, hx.2.2, hy.2.2, one_mul]
  inv_mem' {x} hx := by
    refine ⟨(Subgroup.center P).inv_mem hx.1, (frattini P).inv_mem hx.2.1, ?_⟩
    rw [inv_pow, hx.2.2, inv_one]

theorem mem_centralFrattiniInvolutions {z : P} :
    z ∈ centralFrattiniInvolutions P ↔ z ∈ Subgroup.center P ∧ z ∈ frattini P ∧ z ^ 2 = 1 :=
  Iff.rfl

theorem centralFrattiniInvolutions_le_center :
    centralFrattiniInvolutions P ≤ Subgroup.center P :=
  fun _ hz => hz.1

theorem centralFrattiniInvolutions_le_frattini :
    centralFrattiniInvolutions P ≤ frattini P :=
  fun _ hz => hz.2.1

theorem centralFrattiniInvolutions_sq_eq_one (z : centralFrattiniInvolutions P) : z ^ 2 = 1 :=
  Subtype.ext z.property.2.2

instance centralFrattiniInvolutions_isMulCommutative :
    IsMulCommutative (centralFrattiniInvolutions P) :=
  ⟨⟨fun x y => Subtype.ext (Subgroup.mem_center_iff.mp y.property.1 x)⟩⟩

instance centralFrattiniInvolutions_characteristic : (centralFrattiniInvolutions P).Characteristic := by
  refine Subgroup.characteristic_iff_le_comap.mpr fun φ z hz => ?_
  change φ z ∈ centralFrattiniInvolutions P
  refine ⟨Subgroup.characteristic_iff_le_comap.mp (inferInstance : (Subgroup.center P).Characteristic) φ hz.1,
    Subgroup.characteristic_iff_le_comap.mp (inferInstance : (frattini P).Characteristic) φ hz.2.1, ?_⟩
  rw [← map_pow, hz.2.2, map_one]

variable {P} [Finite P]

/-- A nontrivial Frattini subgroup of a finite 2-group contains a central
subgroup of order two. -/
theorem centralFrattiniInvolutions_ne_bot (hP : IsPGroup 2 P) (hΦ : frattini P ≠ ⊥) :
    centralFrattiniInvolutions P ≠ ⊥ := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨s, hs⟩ := (hP.to_subgroup (frattini P)).exists_card_eq
  have hs0 : s ≠ 0 := by
    intro h
    exact hΦ ((frattini P).eq_bot_of_card_eq (by simpa only [h, pow_zero] using hs))
  have hdiv : 2 ∣ Nat.card (frattini P) := hs.symm ▸ dvd_pow_self 2 hs0
  obtain ⟨Z, hZ, hcentral, hfrattini⟩ := exists_central_prime_le_normal hP (frattini P) hdiv
  have hle : Z ≤ centralFrattiniInvolutions P := by
    intro z hz
    refine ⟨hcentral hz, hfrattini hz, ?_⟩
    have hpow : (⟨z, hz⟩ : Z) ^ 2 = 1 := hZ ▸ pow_card_eq_one'
    exact congrArg Subtype.val hpow
  exact ne_bot_of_le_ne_bot (Z.one_lt_card_iff_ne_bot.mp (by omega)) hle

/-- The central elementary subgroup in a nontrivial Frattini subgroup
has order a positive power of two. -/
theorem exists_card_centralFrattiniInvolutions_eq_two_pow_pos (hP : IsPGroup 2 P)
    (hΦ : frattini P ≠ ⊥) :
    ∃ s : ℕ, 0 < s ∧ Nat.card (centralFrattiniInvolutions P) = 2 ^ s := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨s, hs⟩ := (hP.to_subgroup (centralFrattiniInvolutions P)).exists_card_eq
  refine ⟨s, Nat.pos_of_ne_zero ?_, hs⟩
  intro h
  exact centralFrattiniInvolutions_ne_bot hP hΦ
    ((centralFrattiniInvolutions P).eq_bot_of_card_eq (by simpa only [h, pow_zero] using hs))

end Erdos1160

/-- info: 'Erdos1160.exists_card_centralFrattiniInvolutions_eq_two_pow_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_card_centralFrattiniInvolutions_eq_two_pow_pos
