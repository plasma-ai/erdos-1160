module

public import Erdos1160.FrattiniAutomorphism
public import Erdos1160.FrattiniCoordinates
public import Erdos1160.InnerAutomorphismQuotient

/-!
# The Frattini action of outer automorphisms of a finite 2-group
-/

@[expose] public section

namespace Erdos1160

theorem inner_le_ker_frattini {N : Type*} [Group N] [Finite N] (hN : IsPGroup 2 N) :
    (MulAut.conj : N →* MulAut N).range ≤ (frattiniQuotientMulAut N).ker := by
  obtain ⟨e⟩ := frattini_binary_coordinates hN
  rintro _ ⟨g, rfl⟩
  apply MulEquiv.ext
  intro x
  obtain ⟨n, rfl⟩ := QuotientGroup.mk'_surjective (frattini N) x
  apply e.injective
  change e ((QuotientGroup.mk' (frattini N)) (g * n * g⁻¹)) =
    e ((QuotientGroup.mk' (frattini N)) n)
  simp [mul_assoc]

/-- The action on the Frattini quotient factors through the outer automorphism group. -/
def outerFrattiniAction (N : Type*) [Group N] [Finite N] (hN : IsPGroup 2 N) :
    (MulAut N ⧸ (MulAut.conj : N →* MulAut N).range) →* MulAut (N ⧸ frattini N) :=
  QuotientGroup.lift _ (frattiniQuotientMulAut N) (inner_le_ker_frattini hN)

@[simp] theorem outerFrattiniAction_mk (N : Type*) [Group N] [Finite N] (hN : IsPGroup 2 N)
    (a : MulAut N) : outerFrattiniAction N hN (QuotientGroup.mk a) = frattiniQuotientMulAut N a :=
  rfl

/-- The kernel order divides the number of lifts of a minimum generating tuple. -/
theorem card_ker_outerFrattiniAction_dvd {N : Type*} [Group N] [Finite N] (hN : IsPGroup 2 N)
    {r : ℕ} (hr : Nat.card N = 2 ^ r) :
    Nat.card (outerFrattiniAction N hN).ker ∣ 2 ^ (Group.rank N * (r - Group.rank N)) := by
  let d := Group.rank N
  obtain ⟨k, hk⟩ := (hN.to_subgroup (frattini N)).exists_card_eq
  have hprod := (frattini N).card_mul_index
  rw [(frattini N).index_eq_card, card_frattini_quotient_two_pow_rank hN, hk, ← pow_add, hr]
    at hprod
  have hd : k + d = r := Nat.pow_right_injective (by decide : 1 < (2 : ℕ)) hprod
  have hsub : k = r - d := by omega
  have hdiv := card_ker_frattiniQuotientMulAut_dvd N
  rw [hk, hsub, ← pow_mul, mul_comm (r - d) (Group.rank N)] at hdiv
  unfold outerFrattiniAction
  rw [QuotientGroup.ker_lift]
  exact ((frattiniQuotientMulAut N).ker.card_map_dvd _).trans hdiv

theorem card_ker_outerFrattiniAction_le {N : Type*} [Group N] [Finite N] (hN : IsPGroup 2 N)
    {r : ℕ} (hr : Nat.card N = 2 ^ r) :
    Nat.card (outerFrattiniAction N hN).ker ≤ 2 ^ (Group.rank N * (r - Group.rank N)) :=
  Nat.le_of_dvd (by positivity) (card_ker_outerFrattiniAction_dvd hN hr)

theorem isPGroup_ker_outerFrattiniAction {N : Type*} [Group N] [Finite N] (hN : IsPGroup 2 N) :
    IsPGroup 2 (outerFrattiniAction N hN).ker := by
  unfold outerFrattiniAction
  rw [QuotientGroup.ker_lift]
  exact (isPGroup_ker_frattiniQuotientMulAut N hN).map _

end Erdos1160

/-- info: 'Erdos1160.card_ker_outerFrattiniAction_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_ker_outerFrattiniAction_dvd

/-- info: 'Erdos1160.isPGroup_ker_outerFrattiniAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.isPGroup_ker_outerFrattiniAction
