module

public import Erdos1160.ElementaryExtensionCenterBound
public import Mathlib.GroupTheory.Index

/-!
# Square representatives for elementary extension charts

Central changes of a generator lift preserve its marked action. Their effects
on its square form the norm image in the fixed subgroup of the center.
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Subgroup

variable {N : Type*} [Group N]

/-- The central kernel elements fixed by the marked action. -/
def elementaryFixedCenter (α : MulAut N) : Subgroup N :=
  center N ⊓ α.toMonoidHom.eqLocus (MonoidHom.id N)

/-- An automorphism whose square is inner acts on the center with square one. -/
theorem elementaryCenter_action_sq_eq_id {α : MulAut N}
    (hα : α ^ 2 ∈ (MulAut.conj : N →* MulAut N).range) :
    ∀ z ∈ center N, α (α z) = z := by
  obtain ⟨a, ha⟩ := hα
  intro z hz
  have he : (α ^ 2) z = z := by
    rw [← ha, MulAut.conj_apply, mem_center_iff.mp hz a, mul_assoc, mul_inv_cancel, mul_one]
  simpa only [pow_two, MulAut.mul_apply] using he

/-- The norm sends a central lift change to the associated fixed central square change. -/
def elementaryCenterNorm (α : MulAut N) (hα : ∀ z ∈ center N, α (α z) = z) :
    center N →* elementaryFixedCenter α where
  toFun z := ⟨(z : N) * α (z : N), by
    have hz : α (z : N) ∈ center N := (centerCongr α z).property
    refine ⟨(center N).mul_mem z.property hz, ?_⟩
    change α ((z : N) * α (z : N)) = (z : N) * α (z : N)
    rw [map_mul, hα _ z.property, mem_center_iff.mp z.property (α (z : N))]⟩
  map_one' := by
    apply Subtype.ext
    change (1 : N) * α 1 = 1
    rw [map_one, one_mul]
  map_mul' z t := by
    apply Subtype.ext
    change ((z : N) * (t : N)) * α ((z : N) * (t : N)) =
      ((z : N) * α (z : N)) * ((t : N) * α (t : N))
    rw [map_mul]
    calc
      _ = (z : N) * ((t : N) * α (z : N)) * α (t : N) := by simp only [mul_assoc]
      _ = _ := by
        rw [← mem_center_iff.mp t.property (α (z : N))]
        simp only [mul_assoc]

/-- A center of order eight containing an element of order greater than two
gives at most four fixed central representatives modulo the norm. -/
theorem elementaryCenterNorm_index_le_four [Finite N] (α : MulAut N)
    (hα : ∀ z ∈ center N, α (α z) = z) (hZ : Nat.card (center N) = 8)
    (hZsq : ∃ z : center N, (z : N) ^ 2 ≠ 1) :
    (elementaryCenterNorm α hα).range.index ≤ 4 := by
  let F := elementaryFixedCenter α
  let ν := elementaryCenterNorm α hα
  have hle : F ≤ center N := inf_le_left
  by_cases hF : F = center N
  · obtain ⟨z, hz⟩ := hZsq
    have hzF : (z : N) ∈ F := hF.symm ▸ z.property
    have hfix : α (z : N) = z := hzF.2
    have htwo : 2 ≤ Nat.card ν.range := by
      apply ν.range.one_lt_card_iff_ne_bot.mpr
      intro he
      apply hz
      have hm : ν z ∈ ν.range := ⟨z, rfl⟩
      rw [he, Subgroup.mem_bot] at hm
      have hv := congrArg (fun x : F => (x : N)) hm
      change (z : N) * α (z : N) = 1 at hv
      rw [hfix, ← pow_two] at hv
      exact hv
    have hmul : 2 * ν.range.index ≤ 8 := by
      calc
        _ ≤ Nat.card ν.range * ν.range.index := Nat.mul_le_mul_right _ htwo
        _ = Nat.card F := ν.range.card_mul_index
        _ = 8 := by rw [hF, hZ]
    change ν.range.index ≤ 4
    omega
  · let K := F.subgroupOf (center N)
    have hK : K ≠ ⊤ := by
      intro htop
      apply hF
      refine le_antisymm hle ?_
      intro z hz
      have hzK : (⟨z, hz⟩ : center N) ∈ K := by
        rw [htop]
        exact mem_top _
      exact hzK
    have htwo : 2 ≤ K.index := Subgroup.one_lt_index_of_ne_top hK
    have hmul : 2 * Nat.card K ≤ 8 := by
      calc
        _ ≤ K.index * Nat.card K := Nat.mul_le_mul_right _ htwo
        _ = Nat.card (center N) := K.index_mul_card
        _ = 8 := hZ
    calc
      ν.range.index ≤ Nat.card F := Nat.le_of_dvd Nat.card_pos ν.range.index_dvd_card
      _ = Nat.card K := (Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv).symm
      _ ≤ 4 := by omega

/-- The square fibre has representatives modulo the norm image. The same set
of representatives works for every extension with the specified action. -/
theorem exists_normalized_elementary_square_set [Finite N] (α : MulAut N)
    (hα : ∀ z ∈ center N, α (α z) = z) :
    ∃ A : Set N, Nat.card A ≤ (elementaryCenterNorm α hα).range.index ∧
      ∀ a : N, MulAut.conj a = α ^ 2 → α a = a →
        ∃ z : center N, (z : N) * α (z : N) * a ∈ A := by
  classical
  let F := elementaryFixedCenter α
  let M := (elementaryCenterNorm α hα).range
  by_cases h : ∃ a : N, MulAut.conj a = α ^ 2 ∧ α a = a
  · obtain ⟨a₀, ha₀, hfix₀⟩ := h
    have hcenter : M ≤ center F := by
      intro z _
      exact mem_center_iff.mpr fun u => Subtype.ext (mem_center_iff.mp z.property.1 (u : N))
    let : M.Normal := normal_of_le_center hcenter
    let π := QuotientGroup.mk' M
    let : Finite (F ⧸ M) := Finite.of_surjective π (QuotientGroup.mk'_surjective M)
    let repr (q : F ⧸ M) : F := (QuotientGroup.mk'_surjective M q).choose
    have hrepr (q : F ⧸ M) : π (repr q) = q := (QuotientGroup.mk'_surjective M q).choose_spec
    let liftSquare (q : F ⧸ M) : N := (repr q : N) * a₀
    refine ⟨Set.range liftSquare, ?_, ?_⟩
    · rw [Subgroup.index_eq_card]
      exact Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    · intro a ha hfix
      have htrConj : MulAut.conj (a * a₀⁻¹) = 1 := by
        rw [map_mul, map_inv, ha, ha₀, mul_inv_cancel]
      have htrCent : a * a₀⁻¹ ∈ center N := by
        apply mem_center_iff.mpr
        intro u
        have he := DFunLike.congr_fun htrConj u
        simp only [MulAut.conj_apply, MulAut.one_apply] at he
        have he' := congrArg (· * (a * a₀⁻¹)) he
        simpa only [mul_assoc, inv_mul_cancel, mul_one] using he'.symm
      let u : F := ⟨a * a₀⁻¹, ⟨htrCent, by
        change α (a * a₀⁻¹) = a * a₀⁻¹
        rw [map_mul, map_inv, hfix, hfix₀]⟩⟩
      have hπ : π u = π (repr (π u)) := (hrepr (π u)).symm
      obtain ⟨n, hn, hur⟩ := (QuotientGroup.mk'_eq_mk' M).mp hπ
      obtain ⟨z, hz⟩ := hn
      have hnu : (n : N) * (u : N) = (repr (π u) : N) :=
        (mem_center_iff.mp n.property.1 (u : N)).symm.trans (congrArg Subtype.val hur)
      have hzval : (z : N) * α (z : N) = (n : N) := congrArg Subtype.val hz
      refine ⟨z, ⟨π u, ?_⟩⟩
      change (repr (π u) : N) * a₀ = (z : N) * α (z : N) * a
      rw [← hnu, ← hzval]
      change ((z : N) * α (z : N)) * (a * a₀⁻¹) * a₀ = (z : N) * α (z : N) * a
      simp only [mul_assoc, inv_mul_cancel, mul_one]
  · refine ⟨∅, ?_, fun a ha hfix => (h ⟨a, ha, hfix⟩).elim⟩
    let : IsEmpty (∅ : Set N) := ⟨fun a => a.property⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

/-- For a center of order eight containing a noninvolution, four square
representatives suffice for every marked action. -/
theorem exists_normalized_elementary_square_set_le_four [Finite N] (α : MulAut N)
    (hZ : Nat.card (center N) = 8) (hZsq : ∃ z : center N, (z : N) ^ 2 ≠ 1) :
    ∃ A : Set N, Nat.card A ≤ 4 ∧
      ∀ a : N, MulAut.conj a = α ^ 2 → α a = a →
        ∃ z : center N, (z : N) * α (z : N) * a ∈ A := by
  by_cases ha : α ^ 2 ∈ (MulAut.conj : N →* MulAut N).range
  · let hα := elementaryCenter_action_sq_eq_id ha
    obtain ⟨A, hA, hn⟩ := exists_normalized_elementary_square_set α hα
    exact ⟨A, hA.trans (elementaryCenterNorm_index_le_four α hα hZ hZsq), hn⟩
  · refine ⟨∅, ?_, fun a hconj _ => (ha ⟨a, hconj⟩).elim⟩
    let : IsEmpty (∅ : Set N) := ⟨fun a => a.property⟩
    rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _

/-- Central multiplication of a lift keeps its quotient image and conjugation,
and multiplies its square by the central norm. -/
theorem elementaryExtension_central_mul_lift {E Q : Type*} [Group E] [Group Q]
    (S : GroupExtension N E Q) (x : E) (a : N) (ha : x ^ 2 = S.inl a) (z : center N) :
    let y := S.inl (z : N) * x
    S.rightHom y = S.rightHom x ∧
      S.conjAct y = S.conjAct x ∧
      y ^ 2 = S.inl ((z : N) * S.conjAct x (z : N) * a) := by
  dsimp only
  have hInl (t : N) : S.conjAct (S.inl t) = MulAut.conj t := by
    ext u
    apply S.inl_injective
    rw [GroupExtension.inl_conjAct_comm, MulAut.conj_apply, map_mul, map_mul, map_inv]
  have hz : MulAut.conj (z : N) = 1 := by
    ext u
    simp only [MulAut.conj_apply, MulAut.one_apply]
    rw [← mem_center_iff.mp z.property u, mul_assoc, mul_inv_cancel, mul_one]
  have hmove : x * S.inl (z : N) = S.inl (S.conjAct x (z : N)) * x := by
    rw [GroupExtension.inl_conjAct_comm, mul_assoc _ x⁻¹ x, inv_mul_cancel, mul_one]
  refine ⟨by rw [map_mul, S.rightHom_inl, one_mul], by rw [map_mul, hInl, hz, one_mul], ?_⟩
  calc
    (S.inl (z : N) * x) ^ 2 = S.inl (z : N) * (x * S.inl (z : N)) * x := by
      simp only [pow_two, mul_assoc]
    _ = (S.inl (z : N) * S.inl (S.conjAct x (z : N))) * x ^ 2 := by
      rw [hmove]
      simp only [pow_two, mul_assoc]
    _ = _ := by simp only [ha, map_mul]

/-- A generator whose quotient image squares to one admits a lift with its
original marked action and its square in the chosen representative set. -/
theorem exists_elementaryExtension_lift_with_normalized_square {E Q : Type*} [Group E] [Group Q]
    (S : GroupExtension N E Q) (x : E) (α : MulAut N) (hact : S.conjAct x = α)
    (hsq : S.rightHom x ^ 2 = 1) (A : Set N)
    (hA : ∀ a : N, MulAut.conj a = α ^ 2 → α a = a →
      ∃ z : center N, (z : N) * α (z : N) * a ∈ A) :
    ∃ y : E, S.rightHom y = S.rightHom x ∧ S.conjAct y = α ∧
      ∃ a : A, y ^ 2 = S.inl a := by
  have hmem : x ^ 2 ∈ S.inl.range :=
    S.range_inl_eq_ker_rightHom.symm ▸ MonoidHom.mem_ker.mpr ((map_pow _ _ _).trans hsq)
  obtain ⟨a, ha⟩ := hmem
  have hinner : S.conjAct (S.inl a) = MulAut.conj a := by
    ext u
    apply S.inl_injective
    rw [GroupExtension.inl_conjAct_comm, MulAut.conj_apply, map_mul, map_mul, map_inv]
  have hConj : MulAut.conj a = α ^ 2 := by
    rw [← hinner, ha, map_pow, hact]
  have hfix : α a = a := by
    apply S.inl_injective
    rw [← hact, GroupExtension.inl_conjAct_comm, ha]
    simp only [pow_two, mul_assoc, mul_inv_cancel, mul_one]
  obtain ⟨z, hz⟩ := hA a hConj hfix
  let y := S.inl (z : N) * x
  obtain ⟨hproj, hconj, hysq⟩ := elementaryExtension_central_mul_lift S x a ha.symm z
  exact ⟨y, hproj, hconj.trans hact, ⟨(z : N) * α (z : N) * a, hz⟩, by rwa [hact] at hysq⟩

end Erdos1160

/-- info: 'Erdos1160.exists_normalized_elementary_square_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_normalized_elementary_square_set

/-- info: 'Erdos1160.exists_normalized_elementary_square_set_le_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_normalized_elementary_square_set_le_four

/-- info: 'Erdos1160.exists_elementaryExtension_lift_with_normalized_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_elementaryExtension_lift_with_normalized_square
