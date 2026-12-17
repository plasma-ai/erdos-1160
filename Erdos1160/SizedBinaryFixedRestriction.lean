module

public import Erdos1160.BinaryFixedRestrictionCount
public import Erdos1160.SummandSubsetGrowth

/-! # The dimension-sensitive count of lifts of a fixed binary representation -/

@[expose] public section

open Representation

namespace Erdos1160

/-- The number of residue representations per change of basis grows polynomially in the subgroup index at fixed dimension. -/
theorem card_binary_aut_fixed_restriction_le_sized {G V : Type} [Group G] [Finite G]
    [AddCommGroup V] [Module (ZMod 2) V] [Finite V] (P : Subgroup G) (ho : Odd P.index)
    (ρ : P →* MulAut (Multiplicative V)) :
    Nat.card {φ : G →* MulAut (Multiplicative V) // φ.comp P.subtype = ρ} ≤
      (3 * P.index) ^ Module.finrank (ZMod 2) V * Nat.card (MulAut (Multiplicative V)) := by
  classical
  let A := MonoidAlgebra (ZMod 2) G
  let σ := LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ((binaryMulAutLinearEquiv V).toMonoidHom.comp ρ)
  let W := (coind P.subtype σ).asModule
  let : Finite W := Finite.of_injective (fun w : W => ((coind P.subtype σ).asModuleEquiv w).1)
    (Subtype.val_injective.comp (coind P.subtype σ).asModuleEquiv.injective)
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let d := Module.finrank (ZMod 2) V
  have hV : Nat.card V = 2 ^ d := by rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  apply card_binary_aut_fixed_restriction_le_of_compatible_classes
  intro J _ S hres hd
  apply (card_sized_pairwise_nonisomorphic_linear_retracts_le (P.index * d) d (ModuleCat.of A W) _
      (fun j => ModuleCat.of A (S j).asModule) _ _ hd).trans
  · exact summandSubsetCount_mul_le _ _ ho.pos
  · have hc := card_coinduced_le P σ
    rw [hV, ← pow_mul, Nat.mul_comm d P.index] at hc
    exact hc
  · intro j
    obtain ⟨i, r, he⟩ := exists_split_coinduced_restriction P ho σ (S j) (hres j)
    exact ⟨i, r, fun x => LinearMap.congr_fun he x⟩
  · intro j
    exact (Nat.card_congr (S j).asModuleEquiv.toEquiv).trans_le hV.le

end Erdos1160
