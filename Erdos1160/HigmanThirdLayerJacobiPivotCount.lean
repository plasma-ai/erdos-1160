module

public import Erdos1160.HigmanThirdLayerJacobiCount
public import Erdos1160.BinarySpanningPivotCount

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

/-- Diagonal Jacobi data with standard coordinates at some tail pivots. -/
def DiagonalJacobiPivotRelators {d k r : ℕ} (hk : r ≤ k) (c : ThirdLayerRelatorData d k) : Prop :=
  DiagonalJacobiRelators hk c ∧
    ∃ piv : Fin (k - r) ↪ Idx d, ∀ i (j : Fin (k - r)),
      (c.coeff (piv i)).1 (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd r j)) =
        (Pi.single i 1 : Fin (k - r) → 𝔽₂) j

/-- Groups charted by diagonal Jacobi relators with standard tail pivots. -/
def HasDiagonalJacobiPivotChart {k r : ℕ} (d : ℕ) (hk : r ≤ k) (G : FiniteGrp.{0}) : Prop :=
  ∃ c : ThirdLayerRelatorData d k, DiagonalJacobiPivotRelators hk c ∧ Nonempty (ThirdLayerChart c G)

private theorem jacobiCoefficientMap_leading {d k r : ℕ} (hk : r ≤ k) (b : Idx d → Fin k → 𝔽₂) :
    jacobiCoefficientMap (diagonalCommutatorPairing (le_refl r)) (fun p i => b p (Fin.castLE hk i)) =
      jacobiCoefficientMap (diagonalCommutatorPairing hk) b := by
  have hp (i : Fin d) (v : Fin k → 𝔽₂) :
      diagonalCommutatorPairing (le_refl r) i (fun j => v (Fin.castLE hk j)) =
        diagonalCommutatorPairing hk i v := by
    by_cases hi : i.val < r <;> simp [diagonalCommutatorPairing, hi]
  funext t
  simp only [jacobiCoefficientMap, LinearMap.coe_mk, AddHom.coe_mk, hp]

/-- The leading rows pay for Jacobi constraints and the trailing rows pay for pivot normalization. -/
theorem gWith_diagonalJacobiPivotChart_le {d k r : ℕ} (hd : r ≤ d) (hk : r ≤ k) :
    gWith (HasDiagonalJacobiPivotChart d hk) (2 ^ ((k + 1) + d)) ≤
      2 ^ (r * (d * (d + 1) / 2) - (d.choose 3 - (d - r).choose 3)) *
        (((d * (d + 1) / 2) ^ (k - r) * 2 ^ ((k - r) * (d * (d + 1) / 2 - (k - r)))) *
          (2 ^ (d * (d + 1) / 2) * 2 ^ k)) := by
  classical
  let X := {c : ThirdLayerRelatorData d k // DiagonalJacobiPivotRelators hk c}
  let J := (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing (le_refl r))).ker
  let T := {b : Idx d → Fin (k - r) → 𝔽₂ //
    ∃ piv : Fin (k - r) ↪ Idx d, ∀ i, b (piv i) = Pi.single i 1}
  let L := (Idx d → 𝔽₂) × (Fin k → 𝔽₂)
  let eIdx := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  let encode (c : X) : J × T × L :=
    (⟨fun p i => (c.val.coeff p).1 (Fin.castLE hk i), by
      change jacobiCoefficientMap _ _ = 0
      rw [jacobiCoefficientMap_leading hk]
      exact c.property.1.2⟩,
      ⟨fun p i => (c.val.coeff p).1 (Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd r i)), by
        obtain ⟨piv, hpiv⟩ := c.property.2
        exact ⟨piv, fun i => funext (hpiv i)⟩⟩,
      (fun p => (c.val.coeff p).2), c.val.lowerSquare)
  have hinj : Function.Injective encode := by
    rintro ⟨⟨a, s, act⟩, ha⟩ ⟨⟨b, t, act'⟩, hb⟩ he
    have hlead := congrArg (fun c : J × T × L => c.1.val) he
    have htail := congrArg (fun c : J × T × L => c.2.1.val) he
    have hcenter := congrArg (fun c : J × T × L => c.2.2.1) he
    have hlower : s = t := congrArg (fun c : J × T × L => c.2.2.2) he
    have hact : act = act' := ha.1.1.trans hb.1.1.symm
    have hcoeff : a = b := by
      funext p
      apply Prod.ext
      · funext j
        obtain ⟨i, rfl⟩ := eIdx.surjective j
        cases i with
        | inl i =>
          have hleft : eIdx (Sum.inl i) = Fin.castLE hk i := Fin.ext rfl
          rw [hleft]
          exact congrFun (congrFun hlead p) i
        | inr i =>
          have hright : eIdx (Sum.inr i) =
              Fin.cast (Nat.add_sub_of_le hk) (Fin.natAdd r i) := rfl
          rw [hright]
          exact congrFun (congrFun htail p) i
      · exact congrFun hcenter p
    cases hcoeff
    cases hlower
    cases hact
    rfl
  have htailCard : Nat.card T ≤
      (d * (d + 1) / 2) ^ (k - r) * 2 ^ ((k - r) * (d * (d + 1) / 2 - (k - r))) := by
    have hIdx : Nat.card (Idx d) = d * (d + 1) / 2 :=
      (Nat.card_eq_fintype_card (α := Idx d)).trans (card_idx d)
    simpa only [T, hIdx] using (card_binary_pivot_tables_exists_le (I := Idx d) (m := k - r))
  calc
    _ ≤ Nat.card X := gWith_thirdLayerChart_le (DiagonalJacobiPivotRelators hk)
    _ ≤ Nat.card (J × T × L) := Nat.card_le_card_of_injective encode hinj
    _ = 2 ^ (r * (d * (d + 1) / 2) - (d.choose 3 - (d - r).choose 3)) *
        (Nat.card T * (2 ^ (d * (d + 1) / 2) * 2 ^ k)) := by
      rw [Nat.card_prod, Nat.card_prod]
      change Nat.card (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing (le_refl r))).ker *
        (Nat.card T * Nat.card ((Idx d → 𝔽₂) × (Fin k → 𝔽₂))) = _
      rw [card_ker_diagonalJacobi hd (le_refl r), Nat.card_prod, Nat.card_fun, Nat.card_fun,
        Nat.card_zmod, Nat.card_fin, Nat.card_eq_fintype_card (α := Idx d), card_idx]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ htailCard)

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.gWith_diagonalJacobiPivotChart_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.gWith_diagonalJacobiPivotChart_le
