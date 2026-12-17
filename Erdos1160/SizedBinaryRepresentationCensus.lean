module

public import Erdos1160.BinaryRepresentationSummandCensus
public import Erdos1160.SummandSubsetGrowth

@[expose] public section

namespace Erdos1160

variable {D V W : Type} [Monoid D] [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    [AddCommGroup W] [Module (ZMod 2) W] [Finite W] {I : Type*}
    (σ : Representation (ZMod 2) D W) (ρ : I → Representation (ZMod 2) D V)
    (hs : ∀ j, ∃ (i : (ρ j).IntertwiningMap σ) (r : σ.IntertwiningMap (ρ j)), Function.LeftInverse r i)
    (hd : ∀ i j, Nonempty ((ρ i).Equiv (ρ j)) → i = j)

include σ ρ hs hd

/-- The dimensions of both the common ambient representation and its summands enter the census. -/
theorem card_sized_pairwise_nonisomorphic_split_binary_representations_le {N d : ℕ}
    (hW : Module.finrank (ZMod 2) W ≤ N) (hV : Module.finrank (ZMod 2) V ≤ d) :
    Nat.card I ≤ summandSubsetCount N d := by
  let R := MonoidAlgebra (ZMod 2) D
  let M := ModuleCat.of R σ.asModule
  let X (j : I) := ModuleCat.of R (ρ j).asModule
  let : Finite M := Finite.of_equiv W σ.asModuleEquiv.symm.toEquiv
  let : Module.Finite (ZMod 2) V := Module.Finite.of_finite
  let : Module.Finite (ZMod 2) W := Module.Finite.of_finite
  apply card_sized_pairwise_nonisomorphic_linear_retracts_le N d M _ X
  · intro j
    obtain ⟨i,r,hr⟩ := hs j
    exact ⟨(Representation.IntertwiningMap.equivLinearMapAsModule (ρ j) σ) i,
      (Representation.IntertwiningMap.equivLinearMapAsModule σ (ρ j)) r, hr⟩
  · intro j
    rw [show Nat.card (X j) = Nat.card V from Nat.card_congr (ρ j).asModuleEquiv.toEquiv,
      Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    exact Nat.pow_le_pow_right (by decide) hV
  · rintro i j ⟨e⟩
    let f := (Representation.IntertwiningMap.equivLinearMapAsModule (ρ i) (ρ j)).symm e.toLinearMap
    exact hd i j ⟨f.ofBijective e.bijective⟩
  · rw [show Nat.card M = Nat.card W from Nat.card_congr σ.asModuleEquiv.toEquiv,
      Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
    exact Nat.pow_le_pow_right (by decide) hW

/-- A relative ambient dimension bound gives an exponential in the summand dimension. -/
theorem card_pairwise_nonisomorphic_split_binary_representations_le_mul_pow
    (q : ℕ) (hq : 0 < q) (hW : Module.finrank (ZMod 2) W ≤ q * Module.finrank (ZMod 2) V) :
    Nat.card I ≤ (3*q) ^ Module.finrank (ZMod 2) V :=
  (card_sized_pairwise_nonisomorphic_split_binary_representations_le σ ρ hs hd hW le_rfl).trans
    (summandSubsetCount_mul_le q _ hq)

end Erdos1160
