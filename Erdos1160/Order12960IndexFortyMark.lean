module

public import Erdos1160.Order12960MaximalThreeKernel

@[expose] public section

namespace Erdos1160.Order12960

def HasIndexFortyMark (G : FiniteGrp.{0}) : Prop :=
  IsSimpleGroup G ∧ ∃ H R : Subgroup G, IsCoatom H ∧ Nat.card H = 324 ∧
    Nat.card R = 27 ∧ Subgroup.normalizer (R : Set G) = H ∧ Nat.card (Sylow 3 H) = 4

end Erdos1160.Order12960
