module

public import Erdos1160.FiniteModuleSummandCensus
public import Mathlib.RepresentationTheory.Intertwining

@[expose] public section

namespace Erdos1160

/-- A common split embedding bounds the number of inequivalent binary representations. -/
theorem card_pairwise_nonisomorphic_split_binary_representations_le
    {D V W : Type} [Monoid D] [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] [Finite W] {I : Type*}
    (σ : Representation (ZMod 2) D W) (ρ : I → Representation (ZMod 2) D V)
    (hs : ∀ j, ∃ (i : (ρ j).IntertwiningMap σ) (r : σ.IntertwiningMap (ρ j)),
      Function.LeftInverse r i)
    (hd : ∀ i j, Nonempty ((ρ i).Equiv (ρ j)) → i = j) :
    Nat.card I ≤ 2 ^ Module.finrank (ZMod 2) W := by
  let R := MonoidAlgebra (ZMod 2) D
  let M := ModuleCat.of R σ.asModule
  let X (j : I) := ModuleCat.of R (ρ j).asModule
  let : Finite M := Finite.of_equiv W σ.asModuleEquiv.symm.toEquiv
  have h : Nat.card I ≤ Nat.card M := by
    apply card_pairwise_nonisomorphic_linear_retracts_le M X
    · intro j
      obtain ⟨i,r,hr⟩ := hs j
      exact ⟨(Representation.IntertwiningMap.equivLinearMapAsModule (ρ j) σ) i,
        (Representation.IntertwiningMap.equivLinearMapAsModule σ (ρ j)) r, hr⟩
    · rintro i j ⟨e⟩
      let f := (Representation.IntertwiningMap.equivLinearMapAsModule (ρ i) (ρ j)).symm e.toLinearMap
      exact hd i j ⟨f.ofBijective e.bijective⟩
  let : Module.Finite (ZMod 2) W := Module.Finite.of_finite
  calc
    Nat.card I ≤ Nat.card M := h
    _ = Nat.card W := Nat.card_congr σ.asModuleEquiv.toEquiv
    _ = 2 ^ Module.finrank (ZMod 2) W := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]

end Erdos1160
