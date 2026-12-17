module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.Tactic.Ring

/-!
# Actions of the group of order two on cyclic groups of odd prime-power order

An action is determined by the image of the generator in the unit group.
The prime-power residue ring is local, so one of the two factors of
`1 - x * x` is a unit whenever two is a unit.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

/-- The only square roots of one modulo a positive power of an odd prime
are one and minus one. -/
theorem zmod_odd_prime_pow_square_roots_one {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hr : 0 < r) (x : ZMod (p ^ r)) (hx : x * x = 1) : x = 1 ∨ x = -1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero r := ⟨hr.ne'⟩
  have hpndvd : ¬ p ∣ 2 := fun h => (Nat.dvd_prime Nat.prime_two).mp h |>.elim hp.ne_one hp2
  have htwo : IsUnit (2 : ZMod (p ^ r)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp hr).mpr hpndvd
  have hsum : IsUnit ((1 - x) + (x + 1)) := by
    rw [show (1 - x) + (x + 1) = 2 by ring]
    exact htwo
  have hprod : (1 - x) * (x + 1) = 0 := by
    calc
      (1 - x) * (x + 1) = 1 - x * x := by ring
      _ = 0 := by rw [hx, sub_self]
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with hl | hh
  · exact Or.inr (eq_neg_of_add_eq_zero_left (hl.mul_left_cancel (hprod.trans (mul_zero _).symm)))
  · exact Or.inl ((sub_eq_zero.mp (hh.mul_right_cancel (hprod.trans (zero_mul _).symm))).symm)

private abbrev C2 := Multiplicative (ZMod 2)

private def generator : C2 := Multiplicative.ofAdd 1

private theorem c2_cases (x : C2) : x = 1 ∨ x = generator := by
  have h : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide +kernel
  exact h (Multiplicative.toAdd x)

private theorem generator_mul_self : generator * generator = 1 := by decide +kernel

private theorem card_c2_hom_le {G : Type*} [Group G] (t : G)
    (hroot : ∀ x : G, x * x = 1 → x = 1 ∨ x = t) : Nat.card (C2 →* G) ≤ 2 := by
  classical
  let encode (f : C2 →* G) : Bool := if f generator = 1 then false else true
  have hcases (f : C2 →* G) : f generator = 1 ∨ f generator = t :=
    hroot _ (by rw [← map_mul, generator_mul_self, map_one])
  have hinj : Function.Injective encode := by
    intro f g h
    have hgen : f generator = g generator := by
      by_cases hf : f generator = 1 <;> by_cases hg : g generator = 1
      · exact hf.trans hg.symm
      · simp [encode, hf, hg] at h
      · simp [encode, hf, hg] at h
      · exact ((hcases f).resolve_left hf).trans ((hcases g).resolve_left hg).symm
    apply MonoidHom.ext
    intro x
    rcases c2_cases x with rfl | rfl
    · rw [map_one, map_one]
    · exact hgen
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective encode hinj

/-- At most two actions of the group of order two on a cyclic group of
odd prime-power order exist. -/
theorem card_cyclic_prime_pow_actions_le {p r : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hr : 0 < r) :
    Nat.card (Multiplicative (ZMod 2) →* MulAut (Multiplicative (ZMod (p ^ r)))) ≤ 2 := by
  let G := Multiplicative (ZMod (p ^ r))
  have hcard : Nat.card G = p ^ r := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  let e : MulAut G ≃* (ZMod (p ^ r))ˣ :=
    cast (congrArg (fun n => MulAut G ≃* (ZMod n)ˣ) hcard) (IsCyclic.mulAutMulEquiv G)
  refine card_c2_hom_le (e.symm (-1)) fun a ha => ?_
  have h := congrArg e ha
  rw [map_mul, map_one] at h
  have hval : (e a : ZMod (p ^ r)) * (e a : ZMod (p ^ r)) = 1 := congrArg Units.val h
  rcases zmod_odd_prime_pow_square_roots_one hp hp2 hr _ hval with h' | h'
  · left
    apply e.injective
    rw [map_one]
    exact Units.ext h'
  · right
    apply e.injective
    rw [e.apply_symm_apply]
    exact Units.ext h'

/-- info: 'Erdos1160.card_cyclic_prime_pow_actions_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_cyclic_prime_pow_actions_le

end Erdos1160
