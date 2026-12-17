module

public import Erdos1160.HigmanJacobiTriples
public import Erdos1160.HigmanJacobiRank

import all Erdos1160.HigmanJacobiExteriorColumn

/-!
# Fixed coefficients in an exterior column of the diagonal Jacobi kernel
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

local notation "𝔽₂" => ZMod 2

/-- Specifying one exterior-column entry at each selected upper relator
removes that many free coordinates from the diagonal Jacobi kernel. -/
theorem card_diagonalJacobi_fixedExteriorCoefficients {d k r : ℕ} (hd : r ≤ d) (hk : r ≤ k)
    {I : Type*} [Finite I] (p : I ↪ Idx d) (j : Fin k) (hj : r ≤ j.val) (b : I → 𝔽₂) :
    Nat.card {x : (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)).ker //
      ∀ i, x.val (p i) j = b i} =
      2 ^ (k * (d * (d + 1) / 2) - (d.choose 3 - (d - r).choose 3) - Nat.card I) := by
  classical
  let M := jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hk)
  let read : M.ker →ₗ[𝔽₂] (I → 𝔽₂) :=
    { toFun := fun x i => x.val (p i) j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let fill (v : I → 𝔽₂) (q : Idx d) : Fin k → 𝔽₂ :=
    if h : ∃ i, p i = q then Pi.single j (v h.choose) else 0
  have hzero (v : I → 𝔽₂) (q : Idx d) (i : Fin d) :
      diagonalCommutatorPairing hk i (fill v q) = 0 := by
    dsimp only [fill]
    split
    · exact diagonalCommutatorPairing_single_eq_zero_of_exterior hk i j hj _
    · exact map_zero _
  let sectionOfRead (v : I → 𝔽₂) : M.ker :=
    ⟨fill v, LinearMap.mem_ker.mpr (by
      funext t
      simp only [M, jacobiCoefficientMap, LinearMap.coe_mk, AddHom.coe_mk, hzero, add_zero, Pi.zero_apply])⟩
  have hread (v : I → 𝔽₂) : read (sectionOfRead v) = v := by
    funext i
    have hi : ∃ i', p i' = p i := ⟨i, rfl⟩
    change (if h : ∃ i', p i' = p i then Pi.single j (v h.choose) else 0 : Fin k → 𝔽₂) j = v i
    rw [dite_eq_left hi, Pi.single_eq_same, p.injective hi.choose_spec]
  let fiberEquiv : {x : M.ker // ∀ i, x.val (p i) j = b i} ≃ read.ker :=
    { toFun := fun x => ⟨x.val - sectionOfRead b, LinearMap.mem_ker.mpr (by
        rw [map_sub, show read x.val = b from funext x.property, hread, sub_self])⟩
      invFun := fun y => ⟨y.val + sectionOfRead b, fun i => by
        change read (y.val + sectionOfRead b) i = b i
        rw [map_add, LinearMap.mem_ker.mp y.property, hread, zero_add]⟩
      left_inv := fun x => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun y => Subtype.ext (add_sub_cancel_right _ _) }
  let : Fintype I := Fintype.ofFinite I
  have hRank : Module.finrank 𝔽₂ read.range = Nat.card I := by
    rw [LinearMap.range_eq_top.mpr (fun v => ⟨sectionOfRead v, hread v⟩), finrank_top,
      Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card]
  have hDim := read.finrank_range_add_finrank_ker
  have hJac := finrank_ker_diagonalJacobi_add_choose hd hk
  change Module.finrank 𝔽₂ M.ker + (d.choose 3 - (d - r).choose 3) = k * (d * (d + 1) / 2) at hJac
  have he : Module.finrank 𝔽₂ read.ker =
      k * (d * (d + 1) / 2) - (d.choose 3 - (d - r).choose 3) - Nat.card I := by
    rw [hRank] at hDim
    omega
  rw [Nat.card_congr fiberEquiv, Module.natCard_eq_pow_finrank (K := 𝔽₂), Nat.card_zmod, he]

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.card_diagonalJacobi_fixedExteriorCoefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.card_diagonalJacobi_fixedExteriorCoefficients
