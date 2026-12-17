module

public import Erdos1160.CyclicProductRank
public import Erdos1160.PrimeFourthBinaryValuation
public import Erdos1160.PrimeSquareNonsplitTorus
public import Erdos1160.SplitTorusRank
public import Erdos1160.WreathTwoGeneralLinear
public import Erdos1160.WreathTwoRank
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.FieldTheory.Finite.Basic

/-!
# Generator ranks of binary subgroups in dimension four

A Sylow subgroup is the wreath product of a plane Sylow subgroup with a
group of order two. In the split case its normal torus is a product of
four cyclic groups. In the nonsplit case the torus has two cyclic factors.
-/

@[expose] public section

namespace Erdos1160

local instance primeFourthLinearRankPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance primeFourthLinearRankWreathFinite (G : Type*) [Group G] [Finite G] :
    Finite (WreathTwo G) :=
  Finite.of_equiv ((G × G) × WreathTwoC2) SemidirectProduct.equivProd.symm

variable {p : ℕ} [Fact p.Prime]

local notation "GL₂" => Matrix.GeneralLinearGroup (Fin 2) (ZMod p)
local notation "GL₄" => Matrix.GeneralLinearGroup (Fin 4) (ZMod p)

/-- A Sylow two-subgroup in dimension four is isomorphic to the wreath
product of a plane Sylow two-subgroup with the cyclic group of order two. -/
theorem sylow_two_gl_four_equiv_wreathTwo (hp2 : p ≠ 2) (R : Sylow 2 GL₄) (S : Sylow 2 GL₂) :
    Nonempty (R ≃* WreathTwo S) := by
  let f : WreathTwo S →* GL₄ := wreathTwoGeneralLinearHom (ZMod p) 2 S.toSubgroup
  have hf : Function.Injective f :=
    wreathTwoGeneralLinearHom_injective (ZMod p) 2 S.toSubgroup (by decide)
  let e : WreathTwo S ≃* f.range := MonoidHom.ofInjective hf
  have hcard : Nat.card (WreathTwo S) = Nat.card R := by
    rw [card_wreathTwo, card_sylow_two_gl_four_eq_twice_sq_gl_two hp2 R S]
  obtain ⟨a, ha⟩ := R.isPGroup'.exists_card_eq
  have hw : IsPGroup 2 (WreathTwo S) := IsPGroup.of_card (hcard.trans ha)
  obtain ⟨V, hV⟩ := (hw.of_surjective f.rangeRestrict f.rangeRestrict_surjective).exists_le_sylow
  have hEq : f.range = V.toSubgroup := Subgroup.eq_of_le_of_card_ge hV (by
    rw [← Nat.card_congr e.toEquiv, hcard, Nat.card_congr (R.equiv V).toEquiv])
  exact ⟨(R.equiv V).trans ((MulEquiv.subgroupCongr hEq.symm).trans e.symm)⟩

private theorem rank_two_pgroup_gl_four_le_of_wreath (hp2 : p ≠ 2) {d : ℕ}
    (S : Sylow 2 GL₂) (hS : ∀ K : Subgroup (WreathTwo S), Group.rank K ≤ d)
    (T : Subgroup GL₄) (hT : IsPGroup 2 T) :
    Group.rank T ≤ d := by
  obtain ⟨R, hR⟩ := hT.exists_le_sylow
  obtain ⟨e⟩ := sylow_two_gl_four_equiv_wreathTwo hp2 R S
  let f := e.toMonoidHom.comp (Subgroup.inclusion hR)
  have hf : Function.Injective f := e.injective.comp (Subgroup.inclusion_injective hR)
  exact (Group.rank_congr (MonoidHom.ofInjective hf)).trans_le (hS f.range)

/-- In the split case, every binary subgroup in dimension four has rank
at most six. -/
theorem rank_two_pgroup_gl_four_le_six_of_one_mod_four (hp4 : p % 4 = 1)
    (T : Subgroup GL₄) (hT : IsPGroup 2 T) : Group.rank T ≤ 6 := by
  obtain ⟨S, D, U, hD, ⟨e⟩⟩ := exists_index_two_split_torus_of_one_mod_four hp4
  let : D.Normal := Subgroup.normal_of_index_eq_two hD
  let : IsCyclic (ZMod p)ˣ := inferInstance
  let : IsCyclic U := isCyclic_of_injective U.toSubgroup.subtype U.toSubgroup.subtype_injective
  have hd (K : Subgroup D) : Group.rank K ≤ 2 :=
    group_rank_le_two_of_injective_prod_of_isCyclic (e.toMonoidHom.comp K.subtype)
      (e.injective.comp K.subtype_injective)
  exact rank_two_pgroup_gl_four_le_of_wreath (by omega) S
    (rank_subgroup_wreathTwo_le_twice_add_two D hD.le hd) T hT

/-- In the nonsplit case, every binary subgroup in dimension four has rank
at most four. -/
theorem rank_two_pgroup_gl_four_le_four_of_three_mod_four (hp4 : p % 4 = 3)
    (T : Subgroup GL₄) (hT : IsPGroup 2 T) : Group.rank T ≤ 4 := by
  let S : Sylow 2 GL₂ := Classical.choice inferInstance
  obtain ⟨D, hcyc, hD⟩ := exists_cyclic_index_le_two_of_prime_square_nonsplit
    hp4 S.toSubgroup S.isPGroup'
  have hi : D.index = 1 ∨ D.index = 2 := by
    have := D.index_ne_zero_of_finite
    omega
  let : D.Normal := hi.elim Subgroup.normal_of_index_eq_one Subgroup.normal_of_index_eq_two
  let : IsCyclic D := hcyc
  have hd (K : Subgroup D) : Group.rank K ≤ 1 := by
    let : IsCyclic K := isCyclic_of_injective K.subtype K.subtype_injective
    exact rank_le_one_of_isCyclic
  exact rank_two_pgroup_gl_four_le_of_wreath (by omega) S
    (rank_subgroup_wreathTwo_le_twice_add_two D hD hd) T hT

/-- Over every odd prime field, six generators suffice for all binary
subgroups of the four-dimensional general linear group. -/
theorem rank_two_pgroup_gl_four_le_six (hp2 : p ≠ 2)
    (T : Subgroup GL₄) (hT : IsPGroup 2 T) : Group.rank T ≤ 6 := by
  obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two hp2
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases h4 with h4 | h4
  · exact rank_two_pgroup_gl_four_le_six_of_one_mod_four h4 T hT
  · exact (rank_two_pgroup_gl_four_le_four_of_three_mod_four h4 T hT).trans (by decide)

end Erdos1160

/-- info: 'Erdos1160.sylow_two_gl_four_equiv_wreathTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sylow_two_gl_four_equiv_wreathTwo

/-- info: 'Erdos1160.rank_two_pgroup_gl_four_le_six_of_one_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_two_pgroup_gl_four_le_six_of_one_mod_four

/-- info: 'Erdos1160.rank_two_pgroup_gl_four_le_four_of_three_mod_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_two_pgroup_gl_four_le_four_of_three_mod_four

/-- info: 'Erdos1160.rank_two_pgroup_gl_four_le_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_two_pgroup_gl_four_le_six
