module

public import Erdos1160.PrimeFrattini
public import Erdos1160.PrimeMatrixActionCount
public import Erdos1160.SelfCentralizingOddHall

/-!
# Faithful Frattini actions on self-centralizing Sylow cores
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]
variable {p : ℕ} [Fact p.Prime]

/-- Conjugation on the Frattini quotient of a self-centralizing Sylow
prime core has exactly that core as its kernel. -/
theorem ker_conjNormal_frattiniQuotientMulAut_of_selfCentralizing_sylowCore
    (S : Sylow p G) (hc : Subgroup.centralizer (S.normalCore : Set G) ≤ S.normalCore) :
    ((frattiniQuotientMulAut S.normalCore).comp MulAut.conjNormal).ker = S.normalCore := by
  let R := S.normalCore
  let c : G →* MulAut R := MulAut.conjNormal
  let f := (frattiniQuotientMulAut R).comp c
  have hRp : IsPGroup p R := S.isPGroup'.to_le S.normalCore_le
  have hcP : IsPGroup p c.ker := by
    rw [show c.ker = Subgroup.centralizer (R : Set G) from conjNormal_ker_eq_centralizer R]
    exact hRp.to_le hc
  have hfP : IsPGroup p f.ker := by
    change IsPGroup p ((frattiniQuotientMulAut R).ker.comap c)
    exact (isPGroup_ker_frattiniQuotientMulAut R hRp).comap_of_ker_isPGroup c hcP
  have hmax : f.ker ≤ S.normalCore :=
    Subgroup.normal_le_normalCore.mpr (hfP.le_sylow_of_normal S)
  obtain ⟨d, ⟨e⟩⟩ := frattini_prime_coordinates hRp
  have hcomm (x y : R ⧸ frattini R) : x * y = y * x :=
    e.injective (by rw [map_mul, map_mul, mul_comm])
  have hle : R ≤ f.ker := by
    intro x hx
    rw [MonoidHom.mem_ker]
    apply MulEquiv.ext
    intro y
    let q := QuotientGroup.mk' (frattini R)
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (frattini R) y
    let xR : R := ⟨x, hx⟩
    change q (c x z) = q z
    have he : c x z = xR * z * xR⁻¹ := by
      apply Subtype.ext
      rfl
    rw [he, map_mul, map_mul, map_inv, hcomm (q xR) (q z), mul_inv_cancel_right]
  exact le_antisymm hmax hle

/-- After factoring out the self-centralizing Sylow prime core, the entire
quotient acts faithfully on the core's prime-field Frattini coordinates. -/
theorem exists_sylowCore_frattini_gl_embedding (S : Sylow p G)
    (hc : Subgroup.centralizer (S.normalCore : Set G) ≤ S.normalCore) :
    ∃ d : ℕ, Nonempty ((S.normalCore ⧸ frattini S.normalCore) ≃*
        Multiplicative (Fin d → ZMod p)) ∧
      ∃ f : G ⧸ S.normalCore →* Matrix.GeneralLinearGroup (Fin d) (ZMod p), Function.Injective f := by
  let R := S.normalCore
  let f : G →* MulAut (R ⧸ frattini R) :=
    (frattiniQuotientMulAut R).comp MulAut.conjNormal
  have hker : f.ker = R :=
    ker_conjNormal_frattiniQuotientMulAut_of_selfCentralizing_sylowCore S hc
  let q := QuotientGroup.lift R f hker.ge
  have hq : Function.Injective q := (QuotientGroup.injective_lift_iff R f hker.ge).mpr hker.symm
  obtain ⟨d, ⟨e⟩⟩ := frattini_prime_coordinates (S.isPGroup'.to_le S.normalCore_le)
  let v := (primeCoordinateMulAutEquivGL p d).toMonoidHom.comp (MulAut.congr e).toMonoidHom
  exact ⟨d, ⟨e⟩, v.comp q,
    (primeCoordinateMulAutEquivGL p d).injective.comp ((MulAut.congr e).injective.comp hq)⟩

end Erdos1160

/-- info: 'Erdos1160.exists_sylowCore_frattini_gl_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_sylowCore_frattini_gl_embedding
