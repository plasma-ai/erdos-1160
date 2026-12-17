module

public import Erdos1160.RankSixElementaryCyclicAction
import all Erdos1160.ElementaryEightPairActions
import Mathlib.Data.Fintype.Prod

/-!
# Pairs of commuting involutions on the elementary kernel of order eight

After the first involution has been fixed, four column tables describe
the possible independent commuting involutions. Multiplying the second
involution by the first exchanges two pairs of tables.
-/

@[expose] public section

namespace Erdos1160

private def secondColumns (i : Fin 2) : Cols :=
  if i = 0 then ((1, 0, 0), (1, 1, 0), (0, 0, 1))
  else ((1, 0, 0), (0, 1, 0), (0, 1, 1))

set_option maxRecDepth 8192 in
set_option synthInstance.maxSize 512 in
private theorem commuting_involutions_columns_cover :
    ∀ b : Cols, IsInvolution b → b ≠ identityColumns → b ≠ involutionColumns →
      columnProduct involutionColumns b = columnProduct b involutionColumns →
      b = secondColumns 0 ∨ b = columnProduct involutionColumns (secondColumns 0) ∨
      b = secondColumns 1 ∨ b = columnProduct involutionColumns (secondColumns 1) := by
  unfold IsInvolution
  decide +kernel

private theorem exists_second_columns (b : Cols) (h2 : IsInvolution b) (hn : b ≠ identityColumns)
    (hnd : b ≠ involutionColumns)
    (hc : columnProduct involutionColumns b = columnProduct b involutionColumns) :
    ∃ i : Fin 2, b = secondColumns i ∨ b = columnProduct involutionColumns (secondColumns i) := by
  rcases commuting_involutions_columns_cover b h2 hn hnd hc with h | h | h | h
  · exact ⟨0, Or.inl h⟩
  · exact ⟨0, Or.inr h⟩
  · exact ⟨1, Or.inl h⟩
  · exact ⟨1, Or.inr h⟩

private noncomputable def secondInvolution (i : Fin 2) : MulAut CoordGroup :=
  columnsAut (secondColumns i) ((by decide +kernel : ∀ j : Fin 2, Nondegenerate (secondColumns j)) i)

private def tupleAut := MulAut.congr tupleCoordinates.toMultiplicative

/-- The first member of the two canonical ordered action pairs. -/
private noncomputable def elementaryEightPrimaryInvolution : MulAut ElementaryKernelEight :=
  tupleAut.symm firstInvolution

/-- The second member of either canonical ordered action pair. -/
private noncomputable def elementaryEightSecondaryInvolution (i : Fin 2) : MulAut ElementaryKernelEight :=
  tupleAut.symm (secondInvolution i)

private theorem elementaryEightPrimaryInvolution_ne_one : elementaryEightPrimaryInvolution ≠ 1 := by
  intro h
  have h' : firstInvolution = 1 := by
    simpa only [elementaryEightPrimaryInvolution, MulEquiv.apply_symm_apply, map_one] using congrArg tupleAut h
  have hc := congrArg columns h'
  rw [firstInvolution, columns_columnsAut, columns_one] at hc
  exact (by decide +kernel : involutionColumns ≠ identityColumns) hc

private theorem elementaryEightSecondaryInvolution_ne_one (i : Fin 2) :
    elementaryEightSecondaryInvolution i ≠ 1 := by
  intro h
  have h' : secondInvolution i = 1 := by
    simpa only [elementaryEightSecondaryInvolution, MulEquiv.apply_symm_apply, map_one] using congrArg tupleAut h
  have hc := congrArg columns h'
  rw [secondInvolution, columns_columnsAut, columns_one] at hc
  exact ((by decide +kernel : ∀ j : Fin 2, secondColumns j ≠ identityColumns) i) hc

/-- A commuting ordered pair of independent involutions is conjugate to a
canonical ordered pair after optionally multiplying the second by the first. -/
private theorem elementary_eight_commuting_involution_cover (α β : MulAut ElementaryKernelEight)
    (ha2 : α ^ 2 = 1) (hb2 : β ^ 2 = 1) (ha : α ≠ 1) (hb : β ≠ 1) (hne : β ≠ α)
    (hcomm : Commute α β) :
    ∃ (e : MulAut ElementaryKernelEight) (i : Fin 2),
      MulAut.conj e α = elementaryEightPrimaryInvolution ∧
      (MulAut.conj e β = elementaryEightSecondaryInvolution i ∨
        MulAut.conj e β = elementaryEightPrimaryInvolution * elementaryEightSecondaryInvolution i) := by
  let f := tupleAut
  have ha2' : f α ^ 2 = 1 := by rw [← map_pow, ha2, map_one]
  obtain ⟨u, hu⟩ := (normalize_involution (f α) ha2').resolve_left
    (fun h => ha (f.injective (h.trans f.map_one.symm)))
  let b := MulAut.conj u (f β)
  have hb2' : b ^ 2 = 1 := by rw [show b = MulAut.conj u (f β) from rfl, ← map_pow, ← map_pow, hb2,
    map_one, map_one]
  have hb' : b ≠ 1 := fun h => hb
    (f.injective ((MulAut.conj u).injective (h.trans (by simp))))
  have hne' : b ≠ firstInvolution := fun h => hne
    (f.injective ((MulAut.conj u).injective (h.trans hu.symm)))
  have hc' : firstInvolution * b = b * firstInvolution := by
    rw [← hu]
    change (MulAut.conj u) (f α) * (MulAut.conj u) (f β) = (MulAut.conj u) (f β) * (MulAut.conj u) (f α)
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, hcomm.eq]
  have hαcol : columns firstInvolution = involutionColumns :=
    columns_columnsAut _ _
  have hβcomm : columnProduct involutionColumns (columns b) =
      columnProduct (columns b) involutionColumns := by
    rw [← hαcol, ← columns_mul, ← columns_mul, hc']
  obtain ⟨i, hi | hi⟩ := exists_second_columns (columns b) (columns_square b hb2')
    (fun h => hb' (columns_injective (h.trans columns_one.symm)))
    (fun h => hne' (columns_injective (h.trans hαcol.symm))) hβcomm
  · refine ⟨f.symm u, i, ?_, Or.inl ?_⟩
    · simpa only [elementaryEightPrimaryInvolution, MulAut.conj_apply, map_mul, map_inv,
        MulEquiv.symm_apply_apply] using congrArg f.symm hu
    · have he : b = secondInvolution i :=
        columns_injective (hi.trans (columns_columnsAut _ _).symm)
      simpa only [b, elementaryEightSecondaryInvolution, MulAut.conj_apply, map_mul, map_inv,
        MulEquiv.symm_apply_apply] using congrArg f.symm he
  · refine ⟨f.symm u, i, ?_, Or.inr ?_⟩
    · simpa only [elementaryEightPrimaryInvolution, MulAut.conj_apply, map_mul, map_inv,
        MulEquiv.symm_apply_apply] using congrArg f.symm hu
    · have he : b = firstInvolution * secondInvolution i := columns_injective (by
        rw [columns_mul, hαcol, show columns (secondInvolution i) = secondColumns i from columns_columnsAut _ _]
        exact hi)
      simpa only [b, elementaryEightPrimaryInvolution, elementaryEightSecondaryInvolution,
        MulAut.conj_apply, map_mul, map_inv, MulEquiv.symm_apply_apply] using congrArg f.symm he

private theorem common_fixed_columns_bound (i : Fin 2) :
    Nat.card {z : Vec // applyColumns involutionColumns z = z ∧ applyColumns (secondColumns i) z = z}
      ≤ if i = 0 then 2 else 4 := by
  rw [Nat.card_eq_fintype_card]
  fin_cases i <;> decide +kernel

/-- The two canonical pairs fix two and four common kernel elements. -/
private theorem elementary_eight_common_fixed_involutions_le (i : Fin 2) :
    Nat.card {z : ElementaryKernelEight // elementaryEightPrimaryInvolution z = z ∧
      elementaryEightSecondaryInvolution i z = z} ≤ if i = 0 then 2 else 4 := by
  let e := tupleCoordinates.toMultiplicative
  let e' := e.toEquiv.trans Multiplicative.toAdd
  have hA := columns_columnsAut involutionColumns (by decide +kernel)
  have hB : columns (secondInvolution i) = secondColumns i := columns_columnsAut _ _
  have h : {z : ElementaryKernelEight // elementaryEightPrimaryInvolution z = z ∧
      elementaryEightSecondaryInvolution i z = z} ≃
      {z : Vec // applyColumns involutionColumns z = z ∧ applyColumns (secondColumns i) z = z} :=
    Equiv.subtypeEquiv e' (by
      intro x
      change (_ ∧ _) ↔ applyColumns involutionColumns (e x).toAdd = (e x).toAdd ∧
        applyColumns (secondColumns i) (e x).toAdd = (e x).toAdd
      rw [← hA, ← hB, apply_columns, apply_columns]
      change (_ ∧ _) ↔ (firstInvolution (e x)).toAdd = (e x).toAdd ∧
        ((secondInvolution i) (e x)).toAdd = (e x).toAdd
      rw [Multiplicative.toAdd.injective.eq_iff, Multiplicative.toAdd.injective.eq_iff]
      change e.symm (firstInvolution (e x)) = x ∧ e.symm (secondInvolution i (e x)) = x ↔ _
      simp only [MulEquiv.symm_apply_eq])
  exact (Nat.card_congr h).le.trans (common_fixed_columns_bound i)

private theorem elementary_eight_same_fixed_plane :
    ∀ z : ElementaryKernelEight, elementaryEightPrimaryInvolution z = z ↔
      elementaryEightSecondaryInvolution 1 z = z := by
  let e := tupleCoordinates.toMultiplicative
  have hA := columns_columnsAut involutionColumns (by decide +kernel)
  have hB : columns (secondInvolution 1) = secondColumns 1 := columns_columnsAut _ _
  have hc : ∀ v : Vec, applyColumns involutionColumns v = v ↔
      applyColumns (secondColumns 1) v = v := by decide +kernel
  intro z
  have h := hc (e z).toAdd
  rw [← hA, ← hB, apply_columns, apply_columns,
    Multiplicative.toAdd.injective.eq_iff, Multiplicative.toAdd.injective.eq_iff] at h
  change e.symm (firstInvolution (e z)) = z ↔ e.symm (secondInvolution 1 (e z)) = z
  change firstInvolution (e z) = e z ↔ secondInvolution 1 (e z) = e z at h
  simpa only [MulEquiv.symm_apply_eq] using h

/-- Two normalized pairs suffice for independent commuting binary involutions
in dimension three, allowing the second generator to be changed by the first. -/
theorem exists_elementary_eight_two_active_representatives :
    ∃ (ρ : MulAut ElementaryKernelEight) (σ : Fin 2 → MulAut ElementaryKernelEight),
      ρ ≠ 1 ∧ ρ ^ 2 = 1 ∧ (∀ i, σ i ≠ 1) ∧
      (∀ i, Nat.card {z : ElementaryKernelEight // ρ z = z ∧ σ i z = z} ≤ if i = 0 then 2 else 4) ∧
      (∀ z : ElementaryKernelEight, ρ z = z ↔ σ 1 z = z) ∧
      ∀ α β : MulAut ElementaryKernelEight,
        α ^ 2 = 1 → β ^ 2 = 1 → α ≠ 1 → β ≠ 1 → β ≠ α → Commute α β →
        ∃ (e : MulAut ElementaryKernelEight) (i : Fin 2),
          MulAut.conj e α = ρ ∧ (MulAut.conj e β = σ i ∨ MulAut.conj e β = ρ * σ i) :=
  ⟨elementaryEightPrimaryInvolution, elementaryEightSecondaryInvolution,
    elementaryEightPrimaryInvolution_ne_one, by
      rw [elementaryEightPrimaryInvolution, ← map_pow]
      have h : firstInvolution ^ 2 = 1 := by
        apply columns_injective
        simp only [pow_two, columns_mul, firstInvolution, columns_columnsAut, columns_one]
        decide +kernel
      rw [h, map_one],
    elementaryEightSecondaryInvolution_ne_one,
    elementary_eight_common_fixed_involutions_le, elementary_eight_same_fixed_plane,
    elementary_eight_commuting_involution_cover⟩

end Erdos1160

/-- info: 'Erdos1160.exists_elementary_eight_two_active_representatives' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_elementary_eight_two_active_representatives
