module

public import Erdos1160.Order6048PointedAction
import Erdos1160.PrimeOrderPermutationInventory
import Erdos1160.HigmanThirdLayerRankOneUnion

@[expose] public section

open Subgroup Equiv MulAction

namespace Erdos1160.SeedThirteen

theorem order6048_pointed_exists_model (G : FiniteGrp.{0}) (hG : Nat.card G = 6048) (h : Order6048Pointed28 G) :
    ∃ P : Sylow 3 G, Nat.card P = 27 ∧ ∀ (R : FiniteGrp.{0}), (R ≃* P) → HasPointedGeneratorModel R (Fin 27) 7 G := by
  obtain ⟨hs, X, hfin, P, x, ρ, hcard, hi, htrans, hfix, hfree⟩ := h
  let : IsSimpleGroup G := hs
  let : Finite X := hfin
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have hp : Nat.card P = 27 := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 3) (k := 224) hG (by decide)).1
  obtain ⟨v,hv⟩ := exists_prime_orderOf_dvd_card' (G := G) 7 (hG ▸ (by decide : 7 ∣ 6048))
  refine ⟨P, hp, ?_⟩
  intro R u
  exact pointed_generator_model_of_action (G := G) (d := 27) (q := 7) P.toSubgroup u x ρ hi htrans hfix hfree hcard v hv
    (order6048_sylow_three_join_seven_eq_top G hG P v hv)

end Erdos1160.SeedThirteen
