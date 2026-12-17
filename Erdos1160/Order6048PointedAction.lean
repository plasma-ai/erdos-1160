module

public import Erdos1160.Order6048Generation
public import Erdos1160.PointedGeneratorOfAction
public import Erdos1160.OrderTwentySevenActionInventory
import Erdos1160.PrimeOrderPermutationInventory
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.Order3960RadicalQuotients

@[expose] public section

open Subgroup Equiv MulAction

namespace Erdos1160.SeedThirteen

/-- A faithful transitive action of degree 28 with a unique Sylow-three fixed point. -/
def Order6048Pointed28 (G : FiniteGrp.{0}) : Prop :=
  IsSimpleGroup G ∧ ∃ (X : Type) (_ : Finite X) (P : Sylow 3 G) (x : X) (ρ : G →* Perm X),
    Nat.card X = 28 ∧ Function.Injective ρ ∧ (∀ y, ∃ g, ρ g x = y) ∧
      (∀ g : P, ρ g x = x) ∧ ∀ y ≠ x, ∃ g : P, ρ g y ≠ y

theorem order6048_pointed_of_sylow_count (G : FiniteGrp.{0}) [IsSimpleGroup G] (h : Nat.card (Sylow 3 G) = 28) :
    Order6048Pointed28 G := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := default
  refine ⟨inferInstance, Sylow 3 G, inferInstance, P, P, toPermHom G (Sylow 3 G), h,
    injective_sylow_action_of_simple (h ▸ (by decide : 1 < 28)), exists_smul_eq G P,
    fun g => Sylow.smul_eq_iff_mem_normalizer.mpr (P.le_normalizer g.property), ?_⟩
  intro Q hne
  by_contra! hn
  have hf : Q ∈ fixedPoints P (Sylow 3 G) := mem_fixedPoints.mpr hn
  have hle := P.isPGroup'.sylow_mem_fixedPoints_iff.mp hf
  exact hne (Sylow.ext (P.is_maximal' Q.isPGroup' hle))

end Erdos1160.SeedThirteen
