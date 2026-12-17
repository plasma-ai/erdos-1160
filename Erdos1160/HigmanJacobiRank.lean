module

public import Erdos1160.HigmanCount
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Ring

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- The strictly increasing triples indexing the Jacobi equations. -/
abbrev JacobiTriple (d : ℕ) := {t : Fin d × Fin d × Fin d // t.1 < t.2.1 ∧ t.2.1 < t.2.2}

/-- For a diagonal pairing of rank `r`, only the triples meeting the first `r` indices matter. -/
abbrev SupportedJacobiTriple (d r : ℕ) := {t : JacobiTriple d // t.val.1.val < r}

/-- The coordinates of the commutator pairing in bases realizing its rank. -/
def diagonalCommutatorPairing {d r k : ℕ} (hr : r ≤ k) (v : Fin d) : (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  if hv : v.val < r then LinearMap.proj ⟨v.val, hv.trans_le hr⟩ else 0

/-- The Jacobi residuals of the alternating part of a quadratic coefficient family. -/
def jacobiCoefficientMap {d k : ℕ} (c : Fin d → (Fin k → ZMod 2) →ₗ[ZMod 2] ZMod 2) :
    (Idx d → Fin k → ZMod 2) →ₗ[ZMod 2] (JacobiTriple d → ZMod 2) :=
  { toFun := fun b t => c t.val.1 (b ⟨(t.val.2.1, t.val.2.2), t.property.2.le⟩) +
      c t.val.2.1 (b ⟨(t.val.1, t.val.2.2), (t.property.1.trans t.property.2).le⟩) +
      c t.val.2.2 (b ⟨(t.val.1, t.val.2.1), t.property.1.le⟩)
    map_add' := fun b q => by
      funext t
      simp only [Pi.add_apply, map_add]
      ring
    map_smul' := fun a b => by
      funext t
      simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_add] }

/-- A section obtained by placing each residual in the first coordinate of its triple. -/
def diagonalJacobiSection {d k r : ℕ} (γ : SupportedJacobiTriple d r → ZMod 2) : Idx d → Fin k → ZMod 2 :=
  fun p j => if h : j.val < r ∧ j.val < p.val.1.val ∧ p.val.1 < p.val.2 then
    γ ⟨⟨(⟨j.val, h.2.1.trans p.val.1.isLt⟩, p.val.1, p.val.2), ⟨h.2.1, h.2.2⟩⟩, h.1⟩
  else 0

theorem jacobiCoefficientMap_diagonal_section {d k r : ℕ} (hr : r ≤ k)
    (γ : SupportedJacobiTriple d r → ZMod 2) (t : JacobiTriple d) :
    jacobiCoefficientMap (diagonalCommutatorPairing hr) (diagonalJacobiSection (k := k) γ) t =
      if ht : t.val.1.val < r then γ ⟨t, ht⟩ else 0 := by
  rcases t with ⟨⟨i, j, l⟩, ⟨hij, hjl⟩⟩
  have hil := hij.trans hjl
  have hm (u v w : Fin d) (huv : u ≤ v) (hwu : u < w) :
      diagonalCommutatorPairing hr w (diagonalJacobiSection γ ⟨(u, v), huv⟩) = 0 := by
    by_cases hw : w.val < r
    · have hwu' : ¬ w.val < u.val := not_lt_of_ge hwu.le
      simp [diagonalCommutatorPairing, hw, diagonalJacobiSection, hwu']
    · simp [diagonalCommutatorPairing, hw]
  change diagonalCommutatorPairing hr i (diagonalJacobiSection γ ⟨(j, l), hjl.le⟩) +
    diagonalCommutatorPairing hr j (diagonalJacobiSection γ ⟨(i, l), hil.le⟩) +
    diagonalCommutatorPairing hr l (diagonalJacobiSection γ ⟨(i, j), hij.le⟩) = _
  rw [hm i l j hil.le hij, hm i j l hij.le hil, add_zero, add_zero]
  by_cases hi : i.val < r
  · simp [diagonalCommutatorPairing, hi, diagonalJacobiSection, hij, hjl]
  · simp [diagonalCommutatorPairing, hi]

/-- The Jacobi map of a diagonal pairing has exactly the rank indexed by supported triples. -/
theorem finrank_range_diagonalJacobi {d k r : ℕ} (hr : r ≤ k) :
    Module.finrank (ZMod 2) (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hr)).range =
      Fintype.card (SupportedJacobiTriple d r) := by
  classical
  let M := jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hr)
  let E : (SupportedJacobiTriple d r → ZMod 2) →ₗ[ZMod 2] (JacobiTriple d → ZMod 2) :=
    { toFun := fun γ t => if h : t.val.1.val < r then γ ⟨t, h⟩ else 0
      map_add' := fun γ δ => by
        funext t
        by_cases h : t.val.1.val < r <;> simp [h]
      map_smul' := fun a γ => by
        funext t
        by_cases h : t.val.1.val < r <;> simp [h] }
  have hE : Function.Injective E := by
    intro γ δ h
    funext t
    have he := congrFun h t.val
    simpa [E, t.property] using he
  have hsub : M.range ≤ E.range := by
    rintro _ ⟨b, rfl⟩
    refine ⟨fun t => M b t.val, ?_⟩
    funext t
    by_cases h : t.val.1.val < r
    · simp [E, h]
    · have hj : ¬ t.val.2.1.val < r := fun hj => h (Nat.lt_trans t.property.1 hj)
      have hl : ¬ t.val.2.2.val < r := fun hl => hj (Nat.lt_trans t.property.2 hl)
      simp [E, M, jacobiCoefficientMap, diagonalCommutatorPairing, h, hj, hl]
  have hsur : E.range ≤ M.range := by
    rintro _ ⟨γ, rfl⟩
    exact ⟨diagonalJacobiSection γ, funext (jacobiCoefficientMap_diagonal_section hr γ)⟩
  rw [le_antisymm hsub hsur, LinearMap.finrank_range_of_inj hE, Module.finrank_fintype_fun_eq_card]

/-- Each supported Jacobi triple removes one binary coordinate from the coefficient space. -/
theorem finrank_ker_diagonalJacobi_add {d k r : ℕ} (hr : r ≤ k) :
    Module.finrank (ZMod 2) (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hr)).ker +
      Fintype.card (SupportedJacobiTriple d r) = k * (d * (d + 1) / 2) := by
  have h := LinearMap.finrank_range_add_finrank_ker
    (jacobiCoefficientMap (d := d) (diagonalCommutatorPairing hr))
  rw [finrank_range_diagonalJacobi hr, Module.finrank_pi_fintype] at h
  simpa [Module.finrank_fintype_fun_eq_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_comm, add_comm, card_idx] using h

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.finrank_ker_diagonalJacobi_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.finrank_ker_diagonalJacobi_add
