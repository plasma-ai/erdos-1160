module

public import Erdos1160.HigmanSimsJacobiBreadthRank
public import Erdos1160.HigmanSimsSingleFirstExcess
import all Erdos1160.HigmanSimsAllOrdinaryGeneration
import all Erdos1160.HigmanSimsOrdinaryJacobi

/-!
# The third ordinary height with a nonbinary first layer
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman.SimsOuterProfile.Witness

open CyclicChartAttachment
attribute [local instance] simsReadLayerCommGroup
local notation "𝔽₂" => ZMod 2

variable {m d c : ℕ} {P : SimsOuterProfile m d c} {G : Type*}
  [Group G] [Finite G] [Group.IsNilpotent G] (W : P.Witness G)

include W in
/-- A binary ordinary layer is killed by two, in its original additive group. -/
private theorem two_nsmul_of_unit_radices (i : ℕ) (h : ∀ j, P.radixExponent (i+1) j=1)
    (x : SimsReadAddLayer G (i+1)) : (2:ℕ) • x=0 := by
  obtain ⟨e,_⟩ := W.exists_binaryLayerCoordinates i h
  apply e.injective
  rw [map_nsmul,map_zero]
  ext j
  simp [Pi.smul_apply,nsmul_eq_mul]
  exact Or.inl (by decide)

include W in
/-- Ordinary Jacobi bounds the third height by the breadth of the second
layer whenever weights two and three are elementary. -/
theorem third_height_le_of_elementary_second_third (h₂ : ∀ j, P.radixExponent 2 j=1)
    (h₃ : ∀ j, P.radixExponent 3 j=1) : P.height 3 ≤ 3*(P.breadth 2+1).choose 2 := by
  classical
  let A := SimsReadAddLayer G 2
  let Z := SimsReadAddLayer G 3
  let : Module 𝔽₂ A := AddCommGroup.zmodModule (W.two_nsmul_of_unit_radices 1 h₂)
  let : Module 𝔽₂ Z := AddCommGroup.zmodModule (W.two_nsmul_of_unit_radices 2 h₃)
  let K := P.sites.markedCore W.chart.actual
  let M : K →+ (A →ₗ[𝔽₂] Z) :=
    (AddMonoidHom.toZModLinearMapEquiv 2).toAddMonoidHom.comp
      ((simsRightHomogeneousBracket G 1 2).comp K.subtype)
  let D (x y : K) := simsRightHomogeneousBracket G 1 1 x.val y.val
  have hg := W.chart.actual.coreBracket_generates_of_secondMarks P.sites.mark P.sites.weight_mark
    P.sites.a P.sites.b (fun j => W.chart.eq_mark_of_bracket_eq_single
      (P.sites.mark.strictMono (P.sites.lt j)) (W.second j))
  have hD : Submodule.span 𝔽₂ (Set.range (fun p : K × K => D p.1 p.2)) = ⊤ := by
    let U := Submodule.span 𝔽₂ (Set.range (fun p : K × K => D p.1 p.2))
    have htop : (⊤ : AddSubgroup A) ≤ U.toAddSubgroup := by
      rw [← hg.1]
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨x,hx,y,hy,rfl⟩
      exact Submodule.subset_span ⟨(⟨x,AddSubgroup.subset_closure hx⟩,⟨y,AddSubgroup.subset_closure hy⟩),rfl⟩
    exact top_unique fun u _ => htop (AddSubgroup.mem_top u)
  have hZ : (⨆ x, (M x).range) = ⊤ := by
    let U := ⨆ x, (M x).range
    have htop : (⊤ : AddSubgroup Z) ≤ U.toAddSubgroup := by
      rw [← hg.2 2 (by decide)]
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨w,v,hv,rfl⟩
      rw [simsRightHomogeneousBracket_skew G 2 1]
      apply U.neg_mem
      let x : K := ⟨v,AddSubgroup.subset_closure hv⟩
      exact (le_iSup (fun x : K => (M x).range) x) ⟨w,rfl⟩
    exact top_unique fun u _ => htop (AddSubgroup.mem_top u)
  have hJac (x a b : K) : M x (D a b) ∈ (M a).range ⊔ (M b).range := by
    refine Submodule.mem_sup.mpr ⟨-M a (D b x),Submodule.neg_mem _ ⟨D b x,rfl⟩,
      -M b (D x a),Submodule.neg_mem _ ⟨D x a,rfl⟩,?_⟩
    have hj := simsRightHomogeneousBracket_jacobi_one a.val b.val x.val
    simp only [simsRightHomogeneousBracket_skew G 2 1] at hj
    change -M x (D a b) + -M a (D b x) + -M b (D x a) = 0 at hj
    apply sub_eq_zero.mp
    calc
      _ = -M x (D a b) + -M a (D b x) + -M b (D x a) := by abel
      _ = 0 := hj
  have hb (x : K) : Module.finrank 𝔽₂ (M x).range ≤ P.breadth 2 := by
    obtain ⟨v,hmax⟩ := exists_simsReferenceMaxAdjoint K 2
    have hm := simsMaxAdjointOrder_eq_of_max _ _ v hmax
    have hpow := (P.sites.breadth_spec W.chart.actual (by decide : 0<2)).2
    rw [W.breadth 2 (by decide)] at hpow
    have hcard : Nat.card (M x).range ≤ 2^P.breadth 2 := (hmax x).trans_eq (hm.symm.trans hpow)
    rw [Module.natCard_eq_pow_finrank (K := 𝔽₂),Nat.card_zmod] at hcard
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hcard
  have h := finrank_le_three_mul_choose_of_additive_jacobi_breadth M D hD hZ hJac hb
  have hcard := W.chart.actual.card_homogeneousLayer_eq_two_pow (by decide : 0<3)
  rw [W.radix] at hcard
  change Nat.card Z=2^P.height 3 at hcard
  rw [Module.natCard_eq_pow_finrank (K := 𝔽₂),Nat.card_zmod] at hcard
  rwa [← Nat.pow_right_injective (by decide : 1<2) hcard]

end Erdos1160.Higman.SimsOuterProfile.Witness

/--
info: 'Erdos1160.Higman.SimsOuterProfile.Witness.third_height_le_of_elementary_second_third' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.SimsOuterProfile.Witness.third_height_le_of_elementary_second_third
