module

public import Erdos1160.ExponentTwoGanea
public import Mathlib.GroupTheory.FiniteAbelian.Basic
public import Mathlib.GroupTheory.Schreier

@[expose] public section

open Subgroup
open scoped commutatorElement

namespace Erdos1160

variable {G : Type*} [Group G]

/-- Over a finitely generated group, the commutators and squares of any
finite-index normal subgroup have finite index in the ambient group. -/
theorem finite_exponentTwoLayer_quotient [Group.FG G] (N : Subgroup G) [N.Normal] [N.FiniteIndex] :
    Finite (G ⧸ exponentTwoLayer N) := by
  let q := QuotientGroup.mk' (exponentTwoLayer N)
  let C := N.map q
  let qN := (q.comp N.subtype).codRestrict C (fun n => mem_map_of_mem q n.property)
  have hqN : Function.Surjective qN := by
    intro n
    obtain ⟨x, hx, he⟩ := n.property
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  let _ : Group.FG C := Group.fg_of_surjective hqN
  have hC : C ≤ center (G ⧸ exponentTwoLayer N) := exponentTwoLayer_quotient_central N
  let _ : CommGroup C :=
    { (inferInstance : Group C) with
      mul_comm := fun a b => Subtype.ext (mem_center_iff.mp (hC b.property) a) }
  let _ : Finite C := CommGroup.finite_of_fg_isMulTorsion C fun a =>
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, Subtype.ext (exponentTwoLayer_quotient_square N a.property)⟩
  have hrel : (exponentTwoLayer N).relIndex N = Nat.card C := by
    simpa only [q, QuotientGroup.ker_mk'] using (relIndex_ker N q)
  apply Nat.finite_of_card_ne_zero
  change (exponentTwoLayer N).index ≠ 0
  rw [← relIndex_mul_index (exponentTwoLayer_le N), hrel]
  exact mul_ne_zero Nat.card_pos.ne' FiniteIndex.index_ne_zero

/-- The mod-two Ganea bound for finitely generated groups and finite-index
normal descents. Free groups on finite sets of generators satisfy the ambient
hypothesis. -/
theorem exists_exponentTwoGanea_of_finiteIndex [Group.FG G] {R N : Subgroup G} [N.Normal]
    [N.FiniteIndex] {ι : Type*} [Finite ι] (x : ι → G) (hNR : N ≤ R)
    (hRN : exponentTwoLayer R ≤ N) (hPhi : R ≤ exponentTwoLayer (⊤ : Subgroup G))
    (hx : closure (Set.range x) = ⊤) :
    ∃ r : ℕ, N.relIndex R = 2 ^ r ∧
      (exponentTwoLayer N).relIndex N ≤ (exponentTwoLayer R).relIndex R * 2 ^ (r * Nat.card ι) := by
  let _ := finite_exponentTwoLayer_quotient N
  let q := QuotientGroup.mk' (exponentTwoLayer N)
  let U := R.map q
  let C := N.map q
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have hk : q.ker = exponentTwoLayer N := QuotientGroup.ker_mk' _
  have hkN : q.ker ≤ N := hk.symm ▸ exponentTwoLayer_le N
  have hkR : q.ker ≤ R := hkN.trans hNR
  have hkT : q.ker ≤ exponentTwoLayer R := hk.symm ▸ exponentTwoLayer_mono hNR
  have hC : C ≤ center (G ⧸ exponentTwoLayer N) := exponentTwoLayer_quotient_central N
  let : C.Normal := normal_of_le_center hC
  have hCzero : exponentTwoLayer C = ⊥ := by
    apply eq_bot_iff.mpr
    apply sup_le
    · apply commutator_le.mpr
      intro a ha b _
      rw [(show Commute a b from (mem_center_iff.mp (hC ha) b).symm).commutator_eq]
      exact one_mem _
    · apply normalClosure_le_normal
      rintro _ ⟨a, ha, rfl⟩
      change a ^ 2 ∈ (⊥ : Subgroup (G ⧸ exponentTwoLayer N))
      rw [exponentTwoLayer_quotient_square N ha]
      exact one_mem _
  have hCU : C ≤ U := map_mono hNR
  have hTC : exponentTwoLayer U ≤ C := by
    change exponentTwoLayer (R.map q) ≤ N.map q
    rw [← exponentTwoLayer_map R q hq]
    exact map_mono hRN
  have hPhi' : U ≤ exponentTwoLayer ⊤ := by
    have h := map_mono (f := q) hPhi
    rwa [exponentTwoLayer_map ⊤ q hq, map_top_of_surjective q hq] at h
  have hqx : closure (Set.range (q ∘ x)) = ⊤ := by
    rw [Set.range_comp, ← MonoidHom.map_closure, hx, map_top_of_surjective q hq]
  obtain ⟨r, hr, hb⟩ := exists_exponentTwoGanea (q ∘ x) hCU hTC hPhi' hqx
  have hCr : C.relIndex U = N.relIndex R := by
    change (N.map q).relIndex (R.map q) = _
    rw [relIndex_map_map, sup_eq_left.mpr hkN, sup_eq_left.mpr hkR]
  have hTr : (exponentTwoLayer U).relIndex U = (exponentTwoLayer R).relIndex R := by
    change (exponentTwoLayer (R.map q)).relIndex (R.map q) = _
    rw [← exponentTwoLayer_map R q hq, relIndex_map_map, sup_eq_left.mpr hkT, sup_eq_left.mpr hkR]
  have hNcard : (exponentTwoLayer N).relIndex N = Nat.card C := by
    change (exponentTwoLayer N).relIndex N = Nat.card (N.map q)
    exact ((congrArg (fun S : Subgroup G => S.relIndex N) hk).symm).trans (relIndex_ker N q)
  rw [hCr] at hr
  rw [hCzero, relIndex_bot_left, ← hNcard, hTr] at hb
  exact ⟨r, hr, hb⟩

end Erdos1160

/-- info: 'Erdos1160.exists_exponentTwoGanea_of_finiteIndex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Erdos1160.exists_exponentTwoGanea_of_finiteIndex
