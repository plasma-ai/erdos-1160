module

public import Erdos1160.TwoThreeFourLiftRealization
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Algebra.Group.Units.Equiv

/-!
# The cyclic order-four kernel

The three-cycle lift acts trivially. For an inversion action of the
transposition lift, each relator value has two possibilities.
-/

@[expose] public section

namespace Erdos1160

/-- The cyclic kernel of order four. -/
abbrev CyclicFourKernel := Multiplicative (ZMod 4)

/-- The relator parameters for the trivial and inversion actions. -/
abbrev CyclicFourLiftIndex := (CyclicFourKernel × CyclicFourKernel) ⊕ (Bool × Bool)

local instance cyclicFourLiftFintype : Fintype CyclicFourKernel := inferInstanceAs (Fintype (ZMod 4))
local instance cyclicFourLiftDecidableEq : DecidableEq CyclicFourKernel := inferInstanceAs (DecidableEq (ZMod 4))

/-- The two elements fixed by inversion in the cyclic order-four group. -/
def cyclicFourFixedPoint (b : Bool) : CyclicFourKernel :=
  if b then Multiplicative.ofAdd 2 else 1

/-- Twenty sets of lift data cover the cyclic order-four kernel. -/
def cyclicFourLiftData : CyclicFourLiftIndex → TwoThreeFourLiftData CyclicFourKernel
  | .inl (u, v) => ⟨fun _ => 1, u, v⟩
  | .inr (i, j) => ⟨fun b => if b then 1 else MulEquiv.inv CyclicFourKernel,
      cyclicFourFixedPoint i, cyclicFourFixedPoint j⟩

private theorem cyclicFourFixedPoint_cover (x : CyclicFourKernel) (hx : x⁻¹ = x) :
    ∃ b, x = cyclicFourFixedPoint b :=
  (by decide +kernel : ∀ x : CyclicFourKernel, x⁻¹ = x → ∃ b, x = cyclicFourFixedPoint b) x hx

/-- Each admissible set of lift data is one of the cyclic kernel representatives. -/
theorem cyclic_four_lift_data_cover (d : TwoThreeFourLiftData CyclicFourKernel) (hd : d.Admissible) :
    ∃ i : CyclicFourLiftIndex, ∃ e : MulAut CyclicFourKernel,
      (∀ b n, e (d.action b n) = (cyclicFourLiftData i).action b (e n)) ∧
      e d.square = (cyclicFourLiftData i).square ∧ e d.fourth = (cyclicFourLiftData i).fourth := by
  let : Finite (MulAut CyclicFourKernel) :=
    Finite.of_injective (fun u : MulAut CyclicFourKernel => (u : CyclicFourKernel → CyclicFourKernel))
      DFunLike.coe_injective
  have hcard : Nat.card (MulAut CyclicFourKernel) = 2 := by
    rw [IsCyclic.card_mulAut, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    decide
  have hβ : d.action true = 1 := by
    have h2 := orderOf_dvd_natCard (d.action true)
    rw [hcard] at h2
    have h3 := orderOf_dvd_iff_pow_eq_one.mpr hd.action_cube
    rcases (Nat.dvd_prime Nat.prime_two).mp h2 with h | h
    · exact orderOf_eq_one_iff.mp h
    · rw [h] at h3
      norm_num at h3
  by_cases hα : d.action false = 1
  · refine ⟨.inl (d.square, d.fourth), MulEquiv.refl _, ?_, rfl, rfl⟩
    intro b n
    cases b
    · exact congrArg (fun φ : MulAut CyclicFourKernel => φ n) hα
    · exact congrArg (fun φ : MulAut CyclicFourKernel => φ n) hβ
  · obtain ⟨s, hs, huniq⟩ := (Nat.card_eq_two_iff' (1 : MulAut CyclicFourKernel)).mp hcard
    have hinv : MulEquiv.inv CyclicFourKernel ≠ 1 := by
      intro h
      have hz := congrArg (fun φ : MulAut CyclicFourKernel => φ (Multiplicative.ofAdd 1)) h
      exact (by decide +kernel : (Multiplicative.ofAdd (1 : ZMod 4))⁻¹ ≠ Multiplicative.ofAdd 1) hz
    have hα' := (huniq _ hα).trans (huniq _ hinv).symm
    have hu := hd.square_fixed
    have hv := hd.fourth_fixed
    rw [hα'] at hu
    rw [hβ, mul_one, hα'] at hv
    obtain ⟨i, hi⟩ := cyclicFourFixedPoint_cover d.square hu
    obtain ⟨j, hj⟩ := cyclicFourFixedPoint_cover d.fourth hv
    refine ⟨.inr (i, j), MulEquiv.refl _, ?_, hi, hj⟩
    intro b n
    cases b
    · exact congrArg (fun φ : MulAut CyclicFourKernel => φ n) hα'
    · exact congrArg (fun φ : MulAut CyclicFourKernel => φ n) hβ

/-- There are twenty indices in the cyclic kernel list. -/
theorem card_cyclicFourLiftIndex : Nat.card CyclicFourLiftIndex = 20 := by
  have hc : Nat.card CyclicFourKernel = 4 := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  rw [Nat.card_sum, Nat.card_prod, Nat.card_prod, hc, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

end Erdos1160
