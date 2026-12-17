module

public import Erdos1160.FrattiniInvolutionLift
public import Erdos1160.FrattiniInvolutiveLiftCount
import Mathlib.Tactic.Linarith

/-!
# Fourth powers of Frattini actions

A fourth-power relation in the quotient gives an involution relation for
the square of the lift. Bounds on fourth roots in binary vector spaces
then transfer to the automorphisms of the kernel.
-/

@[expose] public section

namespace Erdos1160

/-- A lift of an element with fourth power one acts with fourth power one
on the Frattini quotient of a finite 2-group kernel. -/
theorem frattiniQuotientMulAut_extension_lift_fourth_eq_one {P E Q : Type*}
    [Group P] [Finite P] [Group E] [Group Q] (hP : IsPGroup 2 P)
    (S : GroupExtension P E Q) {x : E} (hx : S.rightHom x ^ 4 = 1) :
    (frattiniQuotientMulAut P (S.conjAct x)) ^ 4 = 1 := by
  have hq : (S.rightHom (x ^ 2)) ^ 2 = 1 := by
    rw [map_pow, ← pow_mul]
    exact hx
  have h := frattiniQuotientMulAut_extension_lift_sq_eq_one hP S hq
  rw [map_pow, map_pow, ← pow_mul] at h
  exact h

private theorem card_frattini_fourth_roots_le {P : Type*} [Group P] [Finite P]
    (hP : IsPGroup 2 P)
    (hbinary : ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [Finite V],
      Nat.card {e : V ≃ₗ[ZMod 2] V // e ^ 4 = 1} ≤
        64 * (Module.finrank (ZMod 2) V + 1) ^ 3 *
          2 ^ (3 * Module.finrank (ZMod 2) V ^ 2 / 4)) :
    Nat.card {f : MulAut (P ⧸ frattini P) // f ^ 4 = 1} ≤
      64 * (Group.rank P + 1) ^ 3 * 2 ^ (3 * Group.rank P ^ 2 / 4) := by
  let d := Group.rank P
  let V := Fin d → ZMod 2
  obtain ⟨e⟩ := frattini_binary_coordinates hP
  let t : MulAut (P ⧸ frattini P) ≃* Multiplicative (AddAut V) :=
    (MulAut.congr e).trans (MulAutMultiplicative V)
  let A := {f : MulAut (P ⧸ frattini P) // f ^ 4 = 1}
  let B := {e : V ≃ₗ[ZMod 2] V // e ^ 4 = 1}
  let code (a : A) : B :=
    ⟨LinearEquiv.ofBijective ((t a.val).toAdd.toAddMonoidHom.toZModLinearMap 2)
        (t a.val).toAdd.bijective, by
      have h : (t a.val) ^ 4 = 1 := by rw [← map_pow, a.property, map_one]
      apply LinearEquiv.ext
      intro x
      exact congrArg (fun z : Multiplicative (AddAut V) => z.toAdd x) h⟩
  have hinj : Function.Injective code := by
    intro a b h
    apply Subtype.ext
    apply t.injective
    apply AddEquiv.ext
    intro x
    exact congrArg (fun z : B => z.val x) h
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (V ≃ₗ[ZMod 2] V) := Finite.of_injective (fun e : V ≃ₗ[ZMod 2] V => (e : V → V))
    DFunLike.coe_injective
  have hdim : Module.finrank (ZMod 2) V = d := by
    change Module.finrank (ZMod 2) (Fin d → ZMod 2) = d
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hcount := hbinary V
  rw [hdim] at hcount
  exact (Nat.card_le_card_of_injective code hinj).trans hcount

/-- A bound on binary fourth roots bounds the automorphisms of a group of
order `2 ^ n` whose Frattini actions have fourth power one. -/
theorem card_mulAut_frattini_fourth_root_le_of_card (P : Type*) [Group P] [Finite P]
    (hP : IsPGroup 2 P) {n : ℕ} (hcard : Nat.card P = 2 ^ n)
    (hbinary : ∀ (V : Type) [AddCommGroup V] [Module (ZMod 2) V] [Finite V],
      Nat.card {e : V ≃ₗ[ZMod 2] V // e ^ 4 = 1} ≤
        64 * (Module.finrank (ZMod 2) V + 1) ^ 3 *
          2 ^ (3 * Module.finrank (ZMod 2) V ^ 2 / 4)) :
    Nat.card {f : MulAut P // frattiniQuotientMulAut P f ^ 4 = 1} ≤
      64 * (n + 1) ^ 3 * 2 ^ (3 * n ^ 2 / 4) := by
  let d := Group.rank P
  let s : Set (MulAut (P ⧸ frattini P)) := {f | f ^ 4 = 1}
  have hdiv : 2 ^ d ∣ 2 ^ n := by
    have h := (frattini P).index_dvd_card
    rwa [(frattini P).index_eq_card, card_frattini_quotient_two_pow_rank hP, hcard] at h
  have hd : d ≤ n := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    (Nat.le_of_dvd (by positivity) hdiv)
  let k := n - d
  have hnk : d + k = n := Nat.add_sub_of_le hd
  have hsq : 4 * (d * k) + 3 * d ^ 2 ≤ 3 * n ^ 2 := by
    rw [← hnk]
    exact_mod_cast (show (4 : ℤ) * ((d : ℤ) * k) + 3 * (d : ℤ) ^ 2 ≤
        3 * ((d : ℤ) + k) ^ 2 by
      nlinarith only [mul_nonneg (show (0 : ℤ) ≤ d by positivity)
        (show (0 : ℤ) ≤ k by positivity), sq_nonneg (k : ℤ)])
  have he : d * k + 3 * d ^ 2 / 4 ≤ 3 * n ^ 2 / 4 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).2
    omega
  calc
    Nat.card ((frattiniQuotientMulAut P) ⁻¹' s : Set (MulAut P)) ≤
        Nat.card s * 2 ^ (d * k) := card_preimage_frattiniQuotientMulAut_le P hP hcard s
    _ ≤ (64 * (d + 1) ^ 3 * 2 ^ (3 * d ^ 2 / 4)) * 2 ^ (d * k) :=
      Nat.mul_le_mul_right _ (card_frattini_fourth_roots_le hP hbinary)
    _ = 64 * (d + 1) ^ 3 * 2 ^ (d * k + 3 * d ^ 2 / 4) := by
      rw [mul_assoc (64 * (d + 1) ^ 3), ← pow_add, add_comm (3 * d ^ 2 / 4)]
    _ ≤ 64 * (n + 1) ^ 3 * 2 ^ (3 * n ^ 2 / 4) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hd) 3))
        (Nat.pow_le_pow_right (by decide) he)

end Erdos1160

/-- info: 'Erdos1160.frattiniQuotientMulAut_extension_lift_fourth_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.frattiniQuotientMulAut_extension_lift_fourth_eq_one

/-- info: 'Erdos1160.card_mulAut_frattini_fourth_root_le_of_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_mulAut_frattini_fourth_root_le_of_card
