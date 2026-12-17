module

public import Erdos1160.KleinLiftOrbits
public import Erdos1160.TwoThreeFourLiftRealization

@[expose] public section

namespace Erdos1160

local notation "KleinKernel" => Multiplicative (ZMod 2 × ZMod 2)

/-- Thirteen Klein four lift tuples cover the admissible data up to an automorphism of the kernel. -/
theorem klein_two_three_four_lift_cover :
    ∃ models : Fin 13 → TwoThreeFourLiftData KleinKernel,
      ∀ d : TwoThreeFourLiftData KleinKernel, d.Admissible →
        ∃ (i : Fin 13) (e : MulAut KleinKernel),
          (∀ t n, e (d.action t n) = (models i).action t (e n)) ∧
          e d.square = (models i).square ∧ e d.fourth = (models i).fourth := by
  obtain ⟨models, hmodels⟩ := klein_lift_cover
  refine ⟨fun i => ⟨(models i).1, (models i).2.1, (models i).2.2⟩, ?_⟩
  intro d hd
  exact hmodels d.action d.square d.fourth hd.action_sq hd.action_cube hd.action_fourth
    hd.square_fixed hd.fourth_fixed

/-- info: 'Erdos1160.klein_two_three_four_lift_cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms klein_two_three_four_lift_cover

end Erdos1160
