module

public import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# The sign of an involution inverting an eleven-cycle

Such an involution fixes the point outside the eleven-cycle. It has at most
one fixed point within the cycle, since an offset between two fixed points
would equal its own negative modulo eleven. Parity gives two fixed points
in total and hence five transpositions.
-/

@[expose] public section

open Equiv

namespace Erdos1160

/-- An involution that inverts an order-eleven permutation on twelve points is odd. -/
theorem sign_involution_inverting_eleven_cycle {X : Type*} [Fintype X] [DecidableEq X]
    (hX : Fintype.card X = 12) (a b : Perm X) (ha : orderOf a = 11) (hb : b ^ 2 = 1)
    (hab : b * a = a⁻¹ * b) : Perm.sign b = -1 := by
  classical
  have hc : a.IsCycle :=
    Perm.isCycle_of_prime_order' (ha ▸ (by decide : Nat.Prime 11)) (by rw [hX, ha]; decide)
  have hs : a.support.card = 11 := hc.orderOf.symm.trans ha
  have hsupport : (a.support : Set X) = {x | a x ≠ x} := by
    ext x
    exact Perm.mem_support
  have hcOn : a.IsCycleOn (a.support : Set X) := hsupport.symm ▸ hc.isCycleOn
  have hf : Nat.card (Function.fixedPoints a) = 1 := by
    rw [Nat.card_eq_fintype_card, Perm.card_fixedPoints, Perm.sum_cycleType, hX, hs]
  obtain ⟨u, hu⟩ := Nat.card_eq_one_iff_exists.mp hf
  have hcomm (k : ℤ) (x : X) : b ((a ^ k) x) = (a ^ (-k)) (b x) := by
    have he := congrArg (fun t : Perm X => t x) ((show SemiconjBy b a a⁻¹ from hab).zpow_right k)
    change b ((a ^ k) x) = (a⁻¹ ^ k) (b x) at he
    rwa [inv_zpow, ← zpow_neg] at he
  have hbu : b u = (u : X) := by
    have hbua := congrArg (fun t : Perm X => t u) hab
    change b (a u) = a⁻¹ (b u) at hbua
    have hua : a u = (u : X) := u.property
    rw [hua] at hbua
    have hu' : a (b u) = b u := (congrArg a hbua).trans (a.apply_symm_apply _)
    exact congrArg Subtype.val (hu ⟨b u, hu'⟩)
  have hcycleFixed (x y : X) (hx : a x ≠ x) (hy : a y ≠ y)
      (hbx : b x = x) (hby : b y = y) : x = y := by
    obtain ⟨k, hk⟩ := hc.exists_zpow_eq hx hy
    have hk' : (a ^ (-k)) x = y := by
      have he := hcomm k x
      rw [hk, hbx, hby] at he
      exact he.symm
    have hxs : x ∈ a.support := Perm.mem_support.mpr hx
    have hm := (hcOn.zpow_apply_eq_zpow_apply hxs).mp (hk.trans hk'.symm)
    rw [hs, Int.modEq_iff_dvd] at hm
    have hdiv : (11 : ℤ) ∣ k := by omega
    have he := (hcOn.zpow_apply_eq hxs).mpr (by simpa [hs] using hdiv)
    exact he.symm.trans hk
  let f (x : Function.fixedPoints b) : Bool := if a x = (x : X) then true else false
  have hinj : Function.Injective f := by
    intro x y h
    by_cases hx : a x = (x : X) <;> by_cases hy : a y = (y : X)
    · apply Subtype.ext
      exact congrArg (fun z : Function.fixedPoints a => (z : X))
        ((hu ⟨x, hx⟩).trans (hu ⟨y, hy⟩).symm)
    · simp [f, hx, hy] at h
    · simp [f, hx, hy] at h
    · exact Subtype.ext (hcycleFixed x y hx hy x.property y.property)
  have hle : Fintype.card (Function.fixedPoints b) ≤ 2 := by
    simpa only [Fintype.card_bool] using Fintype.card_le_of_injective f hinj
  have hlo : 0 < Fintype.card (Function.fixedPoints b) :=
    Fintype.card_pos_iff.mpr ⟨⟨u, hbu⟩⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm : Fintype.card (Function.fixedPoints b) ≡ 12 [MOD 2] := by
    rw [Perm.card_fixedPoints, Perm.sum_cycleType, ← Finset.card_compl, ← hX]
    exact Perm.card_compl_support_modEq (p := 2) (n := 1) hb
  change Fintype.card (Function.fixedPoints b) % 2 = 12 % 2 at hm
  have hcard : Fintype.card (Function.fixedPoints b) = 2 := by omega
  rw [Perm.sign_of_pow_two_eq_one hb, hX, hcard]
  decide

/-- info: 'Erdos1160.sign_involution_inverting_eleven_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms sign_involution_inverting_eleven_cycle

end Erdos1160
