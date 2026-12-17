module

public import Erdos1160.HigmanSimsJacobiRankProfile
public import Erdos1160.HigmanSimsRankOneMixedSpace

import Erdos1160.HigmanThirdLayerRankOneUnion

/-!
# Count selected mixed rows using one scalar Jacobi projection
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open scoped BigOperators

local notation "𝔽₂" => ZMod 2
local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {m d c : ℕ} {P : SimsOuterProfile m d c}

private def extendMixedRow {n : ℕ} (j₀ : Fin n) (u : {j : Fin n // j ≠ j₀} → 𝔽₂) :
    Fin n → 𝔽₂ :=
  fun j => if h : j = j₀ then 0 else u ⟨j, h⟩

private noncomputable def completeMixedRow {n : ℕ}
    (ℓ : Module.Dual 𝔽₂ (Fin n → 𝔽₂)) (j₀ : Fin n)
    (u : {j : Fin n // j ≠ j₀} → 𝔽₂) (b : 𝔽₂) : Fin n → 𝔽₂ :=
  extendMixedRow j₀ u + (b - ℓ (extendMixedRow j₀ u)) • Pi.basisFun 𝔽₂ _ j₀

private theorem completeMixedRow_eq {n : ℕ}
    (ℓ : Module.Dual 𝔽₂ (Fin n → 𝔽₂)) (j₀ : Fin n) (hℓ : ℓ (Pi.basisFun 𝔽₂ _ j₀) = 1)
    (v : Fin n → 𝔽₂) :
    completeMixedRow ℓ j₀ (fun j => v j.val) (ℓ v) = v := by
  let u := extendMixedRow j₀ (fun j => v j.val)
  have he : u + v j₀ • Pi.basisFun 𝔽₂ _ j₀ = v := by
    funext j
    by_cases h : j = j₀
    · subst j
      simp [u, extendMixedRow, Pi.basisFun_apply]
    · simp [u, extendMixedRow, Pi.basisFun_apply, h]
  have hval : ℓ v - ℓ u = v j₀ := by
    have hmap := congrArg ℓ he
    rw [map_add, map_smul, hℓ, smul_eq_mul, mul_one] at hmap
    rw [← hmap, add_sub_cancel_left]
  change u + (ℓ v - ℓ u) • Pi.basisFun 𝔽₂ _ j₀ = v
  rw [hval, he]

namespace SimsOuterProfile.Witness

variable {G : Type*} [Group G] [Finite G] {W : P.Witness G}

/-- An actual scalar projection of the third-layer action has the given rank. -/
def HasProjectedJacobiRank (W : P.Witness G)
    (ℓ : Module.Dual 𝔽₂ (SimsBinaryLayer P 3)) (a : ℕ) : Prop :=
  ∃ (D : W.BinaryLeadingData) (J : ∀ t, W.BinaryScalarJacobiData D t),
    Module.finrank 𝔽₂ ((mixedJacobiAction J).compr₂ ℓ).range = a

theorem mem_jacobiFirstTables_of_projection {D : W.BinaryLeadingData}
    (J : ∀ t, W.BinaryScalarJacobiData D t) (ℓ : Module.Dual 𝔽₂ (SimsBinaryLayer P 3)) :
    ((mixedJacobiAction J).compr₂ ℓ, W.chart.firstBinaryTable) ∈ simsJacobiFirstTables P
      (Module.finrank 𝔽₂ ((mixedJacobiAction J).compr₂ ℓ).range) := by
  let A := mixedJacobiAction J
  let Θ : SimsScalarActionsOfRank (P.layout.layerSize 1) (P.layout.layerSize 2)
      (Module.finrank 𝔽₂ (A.compr₂ ℓ).range) := ⟨A.compr₂ ℓ, rfl⟩
  let B : SimsScalarJacobiPairingFibre Θ.val
      (fun i => Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.a i)))
      (fun i => Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.b i))) (Pi.basisFun 𝔽₂ _) :=
    ⟨D.pairing, D.alternating, fun x y z => by
      have h : A z (D.pairing x y) + A x (D.pairing y z) + A y (D.pairing z x) = 0 := by
        funext t
        exact (J t).jacobi x y z
      change ℓ (A x (D.pairing y z)) + ℓ (A y (D.pairing z x)) + ℓ (A z (D.pairing x y)) = 0
      rw [add_comm (ℓ (A x (D.pairing y z)) + ℓ (A y (D.pairing z x))), ← add_assoc]
      simpa only [map_add, map_zero] using congrArg ℓ h, D.pivot⟩
  refine ⟨⟨Θ, B⟩, ?_⟩
  change (A.compr₂ ℓ, simsLeadingTable D.pairing (Pi.basisFun 𝔽₂ _) (Pi.basisFun 𝔽₂ _)) = _
  exact congrArg (fun T => (A.compr₂ ℓ, T)) D.firstBinaryTable_eq.symm

end SimsOuterProfile.Witness

private abbrev OtherMixedCoordinates {n : ℕ} (j₀ : Fin n) := {j : Fin n // j ≠ j₀}

/-- At each selected mixed site the scalar action fixes one coordinate once
the other coordinates are specified. -/
theorem gWith_simsProjectedJacobiRankProfilePower_le {R : Type} [Group R] [Finite R]
    [Group.IsNilpotent R] (V : P.Witness R) (a : ℕ) (h₂ : ∀ j, P.radixExponent 2 j = 1)
    (ℓ : Module.Dual 𝔽₂ (SimsBinaryLayer P 3)) (j₀ : Fin (P.layout.layerSize 3))
    (hℓ : ℓ (Pi.basisFun 𝔽₂ _ j₀) = 1) :
    gWith (fun G => ∃ W : P.Witness G, W.chart.power = V.chart.power ∧ W.HasProjectedJacobiRank ℓ a) (2 ^ m) ≤
      2 ^ ((P.layout.layerSize 3 - 1) * Nat.card P.sites.Mixed + V.jacobiBracketExponent a) := by
  classical
  let : Finite (SimsProfileScalarAction P) := Finite.of_injective
    (fun f : SimsProfileScalarAction P => fun x y => f x y)
    (fun _ _ he => LinearMap.ext fun x => LinearMap.ext fun y => congrFun (congrFun he x) y)
  let K := simsJacobiFirstTables P a × (P.sites.Mixed → OtherMixedCoordinates j₀ → 𝔽₂)
  let upper (i : P.sites.Mixed) : SimsBinaryLayer P 1 :=
    Pi.basisFun 𝔽₂ _ (P.sites.core (P.sites.mixedSite i).2)
  let lower (i : P.sites.Mixed) : SimsBinaryLayer P 2 :=
    Pi.basisFun 𝔽₂ _ (P.sites.mixedSite i).1
  let first (k : K) := k.1.val.2
  let mixed (k : K) (i : P.sites.Mixed) (t : Fin (P.layout.layerSize 3)) :=
    (completeMixedRow ℓ j₀ (k.2 i) (k.1.val.1 (upper i) (lower i)) t).val
  refine (gWith_le_of_order_cover ?_).trans ((gWith_simsLeadingKeyProfilePower_le V first mixed h₂).trans ?_)
  · rintro G _ ⟨W, hp, D, J, hJ⟩
    have hm := W.mem_jacobiFirstTables_of_projection J ℓ
    rw [hJ] at hm
    let v (i : P.sites.Mixed) := SimsOuterProfile.Witness.mixedJacobiAction J (upper i) (lower i)
    let k : K := (⟨(_, W.chart.firstBinaryTable), hm⟩, fun i j => v i j.val)
    refine ⟨W, hp, k, rfl, ?_⟩
    funext i t
    change W.chart.selectedMixedTable P.sites i t =
      (completeMixedRow ℓ j₀ (fun j => v i j.val) (ℓ (v i)) t).val
    rw [completeMixedRow_eq ℓ j₀ hℓ]
    exact (SimsOuterProfile.Witness.mixedJacobiAction_entry J
      (P.sites.mixedSite i).1 (P.sites.core (P.sites.mixedSite i).2) t).symm
  · have hcard : Nat.card (OtherMixedCoordinates j₀) = P.layout.layerSize 3 - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl (fun j => j = j₀),
        Fintype.card_fin, Fintype.card_subtype_eq]
    have hfield : Nat.card 𝔽₂ = 2 := Nat.card_eq_fintype_card.trans (ZMod.card 2)
    have hk : Nat.card K = Nat.card (simsJacobiFirstTables P a) *
        2 ^ ((P.layout.layerSize 3 - 1) * Nat.card P.sites.Mixed) := by
      simp only [K, Nat.card_prod, Nat.card_fun, hcard, hfield, ← pow_mul]
    rw [hk]
    calc
      _ ≤ (2 ^ simsJacobiFirstTableExponent (P.layout.layerSize 1) (P.layout.layerSize 2) a *
          2 ^ ((P.layout.layerSize 3 - 1) * Nat.card P.sites.Mixed)) * _ :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_simsJacobiFirstTables_le P a))
      _ = _ := by
        rw [SimsOuterProfile.Witness.jacobiBracketExponent, ← pow_add, ← pow_add]
        congr 1
        omega

/-- Count the projected rank over all power words of the profile. -/
theorem gWith_simsProjectedJacobiRankOuterProfile_le {R : Type*} [Group R] [Finite R]
    (V : P.Witness R) (a : ℕ) (h₂ : ∀ j, P.radixExponent 2 j = 1)
    (ℓ : Module.Dual 𝔽₂ (SimsBinaryLayer P 3)) (j₀ : Fin (P.layout.layerSize 3))
    (hℓ : ℓ (Pi.basisFun 𝔽₂ _ j₀) = 1) :
    gWith (fun G => ∃ W : P.Witness G, W.HasProjectedJacobiRank ℓ a) (2 ^ m) ≤
      2 ^ (simsPowerArrayExponent P.layout P.radixExponent c +
        ((P.layout.layerSize 3 - 1) * Nat.card P.sites.Mixed + V.jacobiBracketExponent a)) := by
  refine gWith_simsOuterProfilePowerUnion_le P (fun _ W => W.HasProjectedJacobiRank ℓ a) _ ?_
  intro G hG W _
  let : Group.IsNilpotent G := (IsPGroup.of_card hG).isNilpotent
  exact (gWith_simsProjectedJacobiRankProfilePower_le W a h₂ ℓ j₀ hℓ).trans_eq
    (by rw [W.jacobiBracketExponent_eq V a])

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.gWith_simsProjectedJacobiRankOuterProfile_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_simsProjectedJacobiRankOuterProfile_le
