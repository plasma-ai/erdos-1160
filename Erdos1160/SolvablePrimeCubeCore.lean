module

public import Erdos1160.CyclicSylowCoreNormal
public import Erdos1160.SolvablePrimePowerCore
public import Erdos1160.PrimeCubeQuotient
import Erdos1160.PrimeMatrixActionCount
import Erdos1160.SolvableGLTwoSylow

/-!
# Normal odd Sylow subgroups in solvable core quotients at prime cube
-/

@[expose] public section

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]

private theorem sylow_normal_of_elementary_square_core
    {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (S : Sylow p G)
    (e : S.normalCore ≃* Multiplicative (Fin 2 → ZMod p))
    (hcentral : Subgroup.centralizer (S.normalCore : Set G) ≤ S.normalCore) :
    S.toSubgroup.Normal := by
  let R := S.normalCore
  let : IsMulCommutative R := ⟨⟨fun x y => e.injective (by rw [map_mul, map_mul, mul_comm])⟩⟩
  have hEq : Subgroup.centralizer (R : Set G) = R :=
    le_antisymm hcentral (Subgroup.le_centralizer R)
  obtain ⟨f, hf⟩ := exists_quotient_injective_mulAut_of_selfCentralizing R hEq
  let lin := (primeCoordinateMulAutEquivGL p 2).toMonoidHom.comp (MulAut.congr e).toMonoidHom
  have hlin : Function.Injective lin :=
    (primeCoordinateMulAutEquivGL p 2).injective.comp (MulAut.congr e).injective
  let g := lin.comp f
  have hg : Function.Injective g := hlin.comp hf
  let q := QuotientGroup.mk' R
  let k := g.rangeRestrict.comp q
  have hk : Function.Surjective k := g.rangeRestrict_surjective.comp (QuotientGroup.mk'_surjective R)
  have hker : k.ker = R := by
    change (g.rangeRestrict.comp q).ker = R
    rw [MonoidHom.ker_comp_of_injective q g.rangeRestrict
      (MonoidHom.rangeRestrict_injective_iff.mpr hg), QuotientGroup.ker_mk']
  let : Group.IsSolvable g.range := Group.isSolvable_of_surjective hk
  let T := S.mapSurjective hk
  have hT : T.toSubgroup.Normal := sylow_normal_of_solvable_gl_two hp5 g.range T
  have hcomap : (T.toSubgroup.comap k).Normal := hT.comap k
  change ((S.toSubgroup.map k).comap k).Normal at hcomap
  rwa [Subgroup.comap_map_eq_self (hker.symm ▸ S.normalCore_le)] at hcomap

/-- At odd part `p^3` for `p ≥ 5`, a solvable group's Sylow two-core
quotient has a normal Sylow `p` subgroup. -/
theorem exists_normal_sylow_of_solvable_prime_cube_core_quotient
    {p a : ℕ} [Fact p.Prime] (P : Sylow 2 G) (hp5 : 5 ≤ p)
    (hG : Nat.card G = 2 ^ a * p ^ 3) :
    ∃ b ≤ a, Nat.card (G ⧸ P.normalCore) = 2 ^ b * p ^ 3 ∧
      ∃ S : Sylow p (G ⧸ P.normalCore), S.toSubgroup.Normal := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  obtain ⟨b, hb, hquot, S, r, hr3, hR, hcentral⟩ :=
    exists_selfCentralizing_prime_core_of_solvable_sylow_two_core_quotient P hp2 hG
  refine ⟨b, hb, hquot, S, ?_⟩
  by_cases hr : r = 3
  · have hnodiv : ¬ p ∣ 2 ^ b := fun hd =>
      hp2 (((Nat.dvd_prime Nat.prime_two).mp (hp.dvd_of_dvd_pow hd)).resolve_left hp.ne_one)
    have hS := (sylow_card_index_of_card_eq_prime_pow_mul S
      (hquot.trans (mul_comm _ _)) hnodiv).1
    have hRS : S.normalCore = S.toSubgroup :=
      Subgroup.eq_of_le_of_card_ge S.normalCore_le (by rw [hS, hR, hr])
    exact hRS ▸ (inferInstance : S.normalCore.Normal)
  by_cases hr2 : r = 2
  · have hsquare : Nat.card S.normalCore = p ^ 2 := hr2 ▸ hR
    let F := Fin (Nat.card S.normalCore)
    let eF := Finite.equivFin S.normalCore
    let groupF := eF.symm.group
    let : Mul F := eF.symm.mul
    let f := eF.symm.mulEquiv.symm
    have hF : Nat.card F = p ^ 2 := (Nat.card_fin _).trans hsquare
    rcases @mulEquiv_prime_square_models F groupF inferInstance p hp hF with hCyc | hElem
    · obtain ⟨ecyc⟩ := hCyc
      let : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
      exact sylow_normal_of_isCyclic_normalCore_of_centralizer_le S
        ((f.trans ecyc).isCyclic.mpr inferInstance) hcentral
    · obtain ⟨eel⟩ := hElem
      let e := AddEquiv.toMultiplicative ((LinearEquiv.finTwoArrow (ZMod p) (ZMod p)).symm.toAddEquiv)
      exact sylow_normal_of_elementary_square_core hp5 S (f.trans (eel.trans e)) hcentral
  have hcyc : IsCyclic S.normalCore := by
    have hsmall : r = 0 ∨ r = 1 := by omega
    rcases hsmall with rfl | rfl
    · exact isCyclic_iff_exists_orderOf_eq_natCard.mpr ⟨1, by simp [hR]⟩
    · exact isCyclic_of_prime_card (p := p) (by simpa only [pow_one] using hR)
  exact sylow_normal_of_isCyclic_normalCore_of_centralizer_le S hcyc hcentral

end Erdos1160

/-- info: 'Erdos1160.exists_normal_sylow_of_solvable_prime_cube_core_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_normal_sylow_of_solvable_prime_cube_core_quotient
