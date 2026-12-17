module

public import Erdos1160.FixedSylowTwoKernelFiber
public import Erdos1160.OuterFrattiniAction

/-!
# Counting outer actions with a fixed odd-index restriction
-/

@[expose] public section

namespace Erdos1160

/-- The lifts of all compatible Frattini actions, with the restriction fixed on
an odd-index subgroup, cost at most the Frattini kernel bound once. -/
theorem card_outer_hom_fixed_restriction_le_frattini {G N : Type*} [Group G] [Finite G]
    [Group N] [Finite N] (P : Subgroup G) (hP : Odd P.index) {r : ℕ}
    (hN : IsPGroup 2 N) (hr : Nat.card N = 2 ^ r)
    (ρ : P →* MulAut N ⧸ (MulAut.conj : N →* MulAut N).range) :
    Nat.card {φ : G →* MulAut N ⧸ (MulAut.conj : N →* MulAut N).range //
      φ.comp P.subtype = ρ} ≤
      Nat.card {ψ : G →* MulAut (N ⧸ frattini N) //
        ψ.comp P.subtype = (outerFrattiniAction N hN).comp ρ} *
        2 ^ (Group.rank N * (r - Group.rank N)) := by
  let : Finite (MulAut N) := Finite.of_injective (fun a : MulAut N => (a : N → N))
    DFunLike.coe_injective
  let V := N ⧸ frattini N
  let : Finite (MulAut V) := Finite.of_injective (fun a : MulAut V => (a : V → V))
    DFunLike.coe_injective
  let π := outerFrattiniAction N hN
  have hc : (Nat.card π.ker).Coprime P.index :=
    ((Nat.coprime_two_left.mpr hP).pow_left _).coprime_dvd_left
      (card_ker_outerFrattiniAction_dvd hN hr)
  exact (card_hom_fixed_restriction_le_mul_two_kernel P π (isPGroup_ker_outerFrattiniAction hN)
    hc ρ).trans (Nat.mul_le_mul_left _ (card_ker_outerFrattiniAction_le hN hr))

end Erdos1160

/-- info: 'Erdos1160.card_outer_hom_fixed_restriction_le_frattini' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_outer_hom_fixed_restriction_le_frattini
