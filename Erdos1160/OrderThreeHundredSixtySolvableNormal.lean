module

public import Erdos1160.BinaryCoordinates
public import Erdos1160.NormalPrime
public import Erdos1160.SolvableNormalAbelian

import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Normal elementary abelian subgroups at order 360

The last nontrivial derived subgroup of a solvable normal subgroup is abelian.
Its prime torsion is characteristic and supplies a normal subgroup upstairs.
-/

@[expose] public section

namespace Erdos1160

private theorem exists_last_nontrivial_derived_series (K : Type*) [Group K] [Nontrivial K]
    [Group.IsSolvable K] : ∃ i, derivedSeries K i ≠ ⊥ ∧ IsMulCommutative (derivedSeries K i) := by
  obtain ⟨i, hi⟩ := Group.IsSolvable.solvable (G := K)
  induction i with
  | zero => exact (top_ne_bot hi).elim
  | succ i ih =>
    by_cases h : derivedSeries K i = ⊥
    · exact ih h
    · exact ⟨i, h, Subgroup.commutator_self_eq_bot_iff.mp hi⟩

private theorem exists_normal_prime_exponent_of_nontrivial_solvable_normal {G : Type*}
    [Group G] [Finite G] (K : Subgroup G) [K.Normal] [Group.IsSolvable K] (hK : K ≠ ⊥) :
    ∃ (N : Subgroup G) (p r : ℕ), N.Normal ∧ p.Prime ∧ 0 < r ∧
      Nat.card N = p ^ r ∧ ∀ x : N, x ^ p = 1 := by
  let : Nontrivial K := K.nontrivial_iff_ne_bot.mpr hK
  obtain ⟨i, hi, hcomm⟩ := exists_last_nontrivial_derived_series K
  let D := derivedSeries K i
  let : D.Characteristic := inferInstanceAs ((derivedSeries K i).Characteristic)
  let : CommGroup D := {(inferInstance : Group D) with mul_comm := hcomm.is_comm.comm}
  have hd : 1 < Nat.card D := D.one_lt_card_iff_ne_bot.mpr hi
  obtain ⟨p, hp, hpdiv⟩ := Nat.exists_prime_and_dvd hd.ne'
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := D) p hpdiv
  let T := (powMonoidHom p : D →* D).ker
  have hxT : x ∈ T := by
    change x ^ p = 1
    rw [← hx, pow_orderOf_eq_one]
  have hxne : x ≠ 1 := by
    intro h
    rw [h, orderOf_one] at hx
    exact hp.ne_one hx.symm
  let : Nontrivial T := ⟨⟨⟨x, hxT⟩, 1, fun h => hxne (congrArg Subtype.val h)⟩⟩
  let : T.Characteristic := Subgroup.characteristic_iff_le_comap.mpr fun f y hy => by
    change f y ^ p = 1
    change y ^ p = 1 at hy
    rw [← map_pow, hy, map_one]
  let B := T.map D.subtype
  let : B.Characteristic := inferInstanceAs ((T.map D.subtype).Characteristic)
  let N := B.map K.subtype
  have hN : N.Normal := inferInstanceAs ((B.map K.subtype).Normal)
  let e : T ≃* N := (T.equivMapOfInjective D.subtype D.subtype_injective).trans
    (B.equivMapOfInjective K.subtype K.subtype_injective)
  have hpow (t : T) : t ^ p = 1 := Subtype.ext t.property
  have hpg : IsPGroup p T := fun t => ⟨1, by simpa only [pow_one] using hpow t⟩
  obtain ⟨r, hr⟩ := hpg.exists_card_eq
  have hrpos : 0 < r := by
    have ht : 1 < Nat.card T := Finite.one_lt_card
    by_contra! h
    have hrzero : r = 0 := by omega
    rw [hr, hrzero, pow_zero] at ht
    omega
  refine ⟨N, p, r, hN, hp, hrpos, (Nat.card_congr e.toEquiv).symm.trans hr, fun y => ?_⟩
  obtain ⟨z, rfl⟩ := e.surjective y
  rw [← map_pow, hpow, map_one]

private theorem prime_power_cases_of_divides_three_hundred_sixty {p r : ℕ} (hp : p.Prime)
    (hr : 0 < r) (hd : p ^ r ∣ 360) :
    (p = 2 ∧ (r = 1 ∨ r = 2 ∨ r = 3)) ∨ (p = 3 ∧ (r = 1 ∨ r = 2)) ∨ (p = 5 ∧ r = 1) := by
  have hpd : p ∣ 360 := (pow_one p ▸ pow_dvd_pow p (show 1 ≤ r by omega)).trans hd
  have hfactor : p ∣ 2 ^ 3 * 3 ^ 2 * 5 := hpd
  have heq {q : ℕ} (hq : q.Prime) (hdq : p ∣ q) : p = q :=
    ((Nat.dvd_prime hq).mp hdq).resolve_left hp.ne_one
  rcases hp.dvd_mul.mp hfactor with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · have hp2 := heq Nat.prime_two (hp.dvd_of_dvd_pow h)
      subst p
      have hl : ¬ 4 ≤ r := fun hl => (by decide : ¬ 2 ^ 4 ∣ 360) ((pow_dvd_pow 2 hl).trans hd)
      exact Or.inl ⟨rfl, by omega⟩
    · have hp3 := heq Nat.prime_three (hp.dvd_of_dvd_pow h)
      subst p
      have hl : ¬ 3 ≤ r := fun hl => (by decide : ¬ 3 ^ 3 ∣ 360) ((pow_dvd_pow 3 hl).trans hd)
      exact Or.inr (Or.inl ⟨rfl, by omega⟩)
  · have hp5 := heq Nat.prime_five h
    subst p
    have hl : ¬ 2 ≤ r := fun hl => (by decide : ¬ 5 ^ 2 ∣ 360) ((pow_dvd_pow 5 hl).trans hd)
    exact Or.inr (Or.inr ⟨rfl, by omega⟩)

/-- A nontrivial solvable normal subgroup of a group of order 360 supplies
one of the elementary abelian kernels used in the count. -/
theorem order_three_hundred_sixty_solvable_normal_cases (G : FiniteGrp.{0}) (hG : Nat.card G = 360)
    (K : Subgroup G) [K.Normal] [Group.IsSolvable K] (hK : K ≠ ⊥) :
    HasNormalPrime 2 G ∨ HasNormalPrime 3 G ∨ (∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4) ∨
      HasNormalPrime 5 G ∨
      (∃ N : Subgroup G, N.Normal ∧ Nonempty (N ≃* Multiplicative (Fin 3 → ZMod 2))) ∨
      (∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) := by
  obtain ⟨N, p, r, hN, hp, hr, hcard, hpow⟩ :=
    exists_normal_prime_exponent_of_nontrivial_solvable_normal K hK
  have hd : p ^ r ∣ 360 := hcard ▸ hG ▸ N.card_subgroup_dvd_card
  rcases prime_power_cases_of_divides_three_hundred_sixty hp hr hd with
    ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨N, hN, hcard⟩
  · exact Or.inr (Or.inr (Or.inl ⟨N, hN, hcard⟩))
  · obtain ⟨d, ⟨e⟩⟩ := Higman.finite_mulEquiv_binary_of_sq_eq_one hpow
    have he := Nat.card_congr e.toEquiv
    change Nat.card N = Nat.card (Fin d → ZMod 2) at he
    rw [hcard, Nat.card_fun, Nat.card_fin, Nat.card_zmod] at he
    have hd' : d = 3 := (Nat.pow_right_injective (by decide : 1 < 2) he).symm
    subst d
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨N, hN, ⟨e⟩⟩))))
  · exact Or.inr (Or.inl ⟨N, hN, hcard⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨N, hN, hcard⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨N, hN, hcard⟩)))

end Erdos1160

/-- info: 'Erdos1160.order_three_hundred_sixty_solvable_normal_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order_three_hundred_sixty_solvable_normal_cases
