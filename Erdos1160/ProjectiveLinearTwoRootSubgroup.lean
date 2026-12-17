module

public import Mathlib.LinearAlgebra.Projectivization.PSL.PSL2
public import Mathlib.GroupTheory.Sylow
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.FinCases

/-!
# The projective root subgroup at a coordinate line
-/

@[expose] public section

open Matrix MulAction Subgroup
open scoped MatrixGroups LinearAlgebra.Projectivization Pointwise

namespace Erdos1160

private def pslTwoUpper (F : Type*) [Field F] : Multiplicative F →* PSL(2, F) where
  toFun x := QuotientGroup.mk (Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 2))
    (j := 1) zero_ne_one x.toAdd)
  map_one' := by simp
  map_mul' a b := by
    change QuotientGroup.mk (Matrix.SpecialLinearGroup.transvection zero_ne_one (a.toAdd + b.toAdd)) = _
    rw [Matrix.SpecialLinearGroup.transvection_add]
    rfl

private theorem pslTwoUpper_injective (F : Type*) [Field F] : Function.Injective (pslTwoUpper F) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  have h := MonoidHom.mem_ker.mp hx
  change QuotientGroup.mk (Matrix.SpecialLinearGroup.transvection (i := (0 : Fin 2))
    (j := 1) zero_ne_one x.toAdd) = (1 : PSL(2, F)) at h
  rw [QuotientGroup.eq_one_iff, Matrix.SpecialLinearGroup.transvection_mem_center_iff] at h
  exact h

noncomputable def pslTwoInfinity (F : Type*) [Field F] : ℙ F (Fin 2 → F) :=
  Projectivization.mk F (Pi.single (0 : Fin 2) (1 : F)) (Pi.single_ne_zero_iff.mpr one_ne_zero)

/-- The Iwasawa subgroup at infinity consists precisely of the images
of upper unitriangular matrices. -/
private theorem iwasawaT_infinity_eq_upper_range (F : Type*) [Field F] :
    PSL.iwasawaT (pslTwoInfinity F) = (pslTwoUpper F).range := by
  classical
  change (Matrix.SpecialLinearGroup.lineStab (pslTwoInfinity F).submodule).map _ = _
  rw [pslTwoInfinity, Projectivization.submodule_mk]
  apply le_antisymm
  · rintro _ ⟨A, hA, rfl⟩
    have hrow (j : Fin 2) : A 1 j = (Pi.single j (1 : F) : Fin 2 → F) 1 := by
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hA (Pi.single j (1 : F)))
      have h := congrFun hb (1 : Fin 2)
      apply sub_eq_zero.mp
      simpa [Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec, Matrix.mulVec_single_one,
        Pi.single_apply] using h.symm
    have h10 : A 1 0 = 0 := by simpa using hrow 0
    have h11 : A 1 1 = 1 := by simpa using hrow 1
    have h00 : A 0 0 = 1 := by
      have hd := A.det_coe
      rw [Matrix.det_fin_two] at hd
      simpa only [h10, h11, mul_one, mul_zero, sub_zero] using hd
    refine ⟨Multiplicative.ofAdd (A 0 1), ?_⟩
    apply congrArg (QuotientGroup.mk' (Subgroup.center SL(2, F)))
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.transvection_coe,
        h00, h10, h11]
  · rintro _ ⟨b, rfl⟩
    exact ⟨_, SL2Gen.transvection_mem_lineStab (i := (0 : Fin 2)) (j := 1) zero_ne_one b.toAdd, rfl⟩

/-- A coordinate root subgroup has order equal to the size of the field. -/
theorem card_iwasawaT_projective_linear_two (F : Type*) [Field F] [Finite F]
    (x : ℙ F (Fin 2 → F)) : Nat.card (PSL.iwasawaT x) = Nat.card F := by
  classical
  obtain ⟨g, rfl⟩ := exists_smul_eq PSL(2, F) (pslTwoInfinity F) x
  have hc : PSL.iwasawaT (g • pslTwoInfinity F) = MulAut.conj g • PSL.iwasawaT (pslTwoInfinity F) :=
    (PSL2.Iwasawa (F := F)).is_conj g _
  rw [hc, iwasawaT_infinity_eq_upper_range]
  have ec := Subgroup.equivSMul (MulAut.conj g) (pslTwoUpper F).range
  exact (Nat.card_congr ec.toEquiv).symm.trans
    (Nat.card_congr (MonoidHom.ofInjective (pslTwoUpper_injective F)).toEquiv).symm

/-- In a primitive action of a simple finite group, an equivariant family
of proper nontrivial Sylow subgroups has point stabilizers equal to the
corresponding Sylow normalizers. -/
theorem sylow_normalizer_eq_stabilizer_of_primitive {G X : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] [MulAction G X] [Nontrivial X] [IsPreprimitive G X] {p : ℕ}
    (U : X → Sylow p G) (hU : ∀ (g : G) (x : X), U (g • x) = g • U x) (x : X)
    (hbot : (U x : Subgroup G) ≠ ⊥) (htop : (U x : Subgroup G) ≠ ⊤) :
    normalizer (U x : Set G) = stabilizer G x := by
  have hle : stabilizer G x ≤ normalizer (U x : Set G) := by
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    rw [← hU, mem_stabilizer_iff.mp hg]
  have hproper : normalizer (U x : Set G) ≠ ⊤ := by
    intro he
    let : (U x : Subgroup G).Normal := Subgroup.normalizer_eq_top_iff.mp he
    exact (IsSimpleGroup.eq_bot_or_eq_top_of_normal (U x : Subgroup G)).elim hbot htop
  exact le_antisymm ((isCoatom_iff_ge_of_le.mp
    (IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive (G := G) x)).2 _ hproper hle) hle

/-- The root subgroup family identifies all projective points with Sylow
subgroups once its order is the characteristic part of the group order. -/
noncomputable def projectiveLinearTwoSylowLineEquiv (F : Type*) [Field F] [Finite F]
    {p : ℕ} [Fact p.Prime] (hF : 4 ≤ Nat.card F)
    (hprimary : p ^ (Nat.card PSL(2, F)).factorization p = Nat.card F)
    (hproper : Nat.card F < Nat.card PSL(2, F)) : ℙ F (Fin 2 → F) ≃ Sylow p PSL(2, F) := by
  let G := PSL(2, F)
  let X := ℙ F (Fin 2 → F)
  change Nat.card F < Nat.card G at hproper
  let : IsSimpleGroup G := Matrix.ProjectiveSpecialLinearGroup.rank_two_simple hF
  have hX : Nat.card X = Nat.card F + 1 :=
    Projectivization.card_of_finrank_two F (Fin 2 → F) (by simp)
  let : Nontrivial X := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let U (x : X) : Sylow p G := Sylow.ofCard (PSL.iwasawaT x)
    ((card_iwasawaT_projective_linear_two F x).trans hprimary.symm)
  have hU (g : G) (x : X) : U (g • x) = g • U x := by
    apply Sylow.ext
    exact (PSL2.Iwasawa (F := F)).is_conj g x
  apply Equiv.ofBijective U
  constructor
  · intro x y hxy
    obtain ⟨g, rfl⟩ := exists_smul_eq G x y
    have hc : Nat.card (U x) = Nat.card F := card_iwasawaT_projective_linear_two F x
    have hbot : (U x : Subgroup G) ≠ ⊥ := by
      intro h
      have he := (Subgroup.eq_bot_iff_card _).mp h
      omega
    have htop : (U x : Subgroup G) ≠ ⊤ := by
      intro h
      rw [show Nat.card (U x) = Nat.card G by rw [h, Subgroup.card_top]] at hc
      omega
    have hn := sylow_normalizer_eq_stabilizer_of_primitive U hU x hbot htop
    have hg := Sylow.smul_eq_iff_mem_normalizer.mp ((hU g x).symm.trans hxy.symm)
    exact (mem_stabilizer_iff.mp (hn ▸ hg)).symm
  · intro Q
    obtain ⟨g, hg⟩ := exists_smul_eq G (U (pslTwoInfinity F)) Q
    exact ⟨g • pslTwoInfinity F, (hU _ _).trans hg⟩

end Erdos1160

/-- info: 'Erdos1160.card_iwasawaT_projective_linear_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_iwasawaT_projective_linear_two
