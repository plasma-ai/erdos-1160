module

public import Erdos1160.FixedFreeDihedralRankFourChart
public import Erdos1160.RankFourDihedralFrattiniMarks
public import Erdos1160.RankFourFixedFreeFrattiniMarking
public import Erdos1160.HigmanThirdLayerRankOneUnion

import Mathlib.Tactic.FinCases

/-!
# Rank-four fixed-free dihedral cores of order 256

For each of the two Frattini models, ten coordinates in the order-sixteen
Frattini subgroup determine the class of the split dihedral extension.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup
open scoped commutatorElement

namespace Erdos1160

/-- A split dihedral quotient acting fixed-point-freely by rotation on a
rank-four core of order 256. -/
def HasRankFourFixedFreeDihedralCore1536 (E : FiniteGrp.{0}) : Prop :=
  ∃ K : FiniteGrp.{0}, Nat.card K = 256 ∧ Group.rank K = 4 ∧
    ∃ ψ : DihedralGroup 3 →* MulAut K,
      (∀ k, ψ (.r 1) k = k → k = 1) ∧ Nonempty (E ≃* K ⋊[ψ] DihedralGroup 3)

private abbrev MarkQuotient := DihedralBinaryPlane × DihedralBinaryPlane

private structure RankFourFixedFreeMark (b : Bool) (E : FiniteGrp.{0}) where
  core : FiniteGrp.{0}
  ψ : DihedralGroup 3 →* MulAut core
  hf : ∀ k, ψ (.r 1) k = k → k = 1
  iso : E ≃* core ⋊[ψ] DihedralGroup 3
  S : GroupExtension (RankFourFrattiniModel b) core MarkQuotient
  x : Fin 2 → core
  hr : ∀ n, ψ (.r 1) (S.inl n) = S.inl (rankFourFrattiniRotation b n)
  ht : ∀ n, ψ (.sr 0) (S.inl n) = S.inl (rankFourFrattiniReflection n)
  hq : ∀ i, S.rightHom (rankFourRotationLifts (ψ (.r 1)) x i) = rankFourDihedralQuotientGenerator i
  htx : ∀ i, S.rightHom (ψ (.sr 0) (x i)) = S.rightHom (x i)

private theorem rankFourFixedFreeDihedralMark_cover (E : FiniteGrp.{0})
    (hE : HasRankFourFixedFreeDihedralCore1536 E) :
    ∃ b, Nonempty (RankFourFixedFreeMark b E) := by
  obtain ⟨K, hK, hRank, ψ, hfree, ⟨iso⟩⟩ := hE
  obtain ⟨b, u, hur, hut⟩ := exists_rank_four_frattini_dihedral_marking hK hRank ψ hfree
  obtain ⟨e, x, hx, hrot, ht⟩ :=
    exists_rank_four_dihedral_frattini_marks (IsPGroup.of_card (n := 8) hK) hRank ψ hfree
  let S := changeKernel u (extensionOfQuotient (frattini K) e)
  have hrS (n : RankFourFrattiniModel b) :
      ψ (.r 1) (S.inl n) = S.inl (rankFourFrattiniRotation b n) :=
    (congrArg Subtype.val (hur n)).symm
  have htS (n : RankFourFrattiniModel b) :
      ψ (.sr 0) (S.inl n) = S.inl (rankFourFrattiniReflection n) :=
    (congrArg Subtype.val (hut n)).symm
  have hq (i : Fin 4) :
      S.rightHom (rankFourRotationLifts (ψ (.r 1)) x i) = rankFourDihedralQuotientGenerator i := by
    fin_cases i
    · exact hx 0
    · exact hrot 0
    · exact hx 1
    · exact hrot 1
  exact ⟨b, ⟨⟨K, ψ, hfree, iso, S, x, hrS, htS, hq, fun i => congrArg e (ht i)⟩⟩⟩

private theorem card_markQuotient : Nat.card MarkQuotient = 16 := by
  have h : Nat.card DihedralBinaryPlane = 4 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_fun, Nat.card_fin, Nat.card_zmod]
    decide +kernel
  rw [Nat.card_prod, h]

private theorem markQuotient_sq_eq_one (x : MarkQuotient) : x ^ 2 = 1 := by
  have h (a : DihedralBinaryPlane) : a ^ 2 = 1 := by
    apply Multiplicative.toAdd.injective
    ext i
    change 2 • a.toAdd i = 0
    rw [two_nsmul]
    exact CharTwo.add_self_eq_zero _
  exact Prod.ext (h x.1) (h x.2)

variable {b : Bool} {E : FiniteGrp.{0}}

private def RankFourFixedFreeMark.cross (m : RankFourFixedFreeMark b E) (i : Fin 2) : m.core :=
  ⁅m.x 0, ![m.x 1, m.ψ (.r 1) (m.x 1)] i⁆

private def RankFourFixedFreeMark.reflect (m : RankFourFixedFreeMark b E) (i : Fin 2) : m.core :=
  m.ψ (.sr 0) (m.x i) * (m.x i)⁻¹

private theorem RankFourFixedFreeMark.square_mem (m : RankFourFixedFreeMark b E) (i : Fin 2) :
    (m.x i) ^ 2 ∈ m.S.inl.range := by
  rw [m.S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_pow, markQuotient_sq_eq_one]

private theorem RankFourFixedFreeMark.cross_mem (m : RankFourFixedFreeMark b E) (i : Fin 2) :
    m.cross i ∈ m.S.inl.range := by
  rw [m.S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, cross, map_commutatorElement,
    commutatorElement_eq_one_iff_mul_comm]
  exact mul_comm _ _

private theorem RankFourFixedFreeMark.reflect_mem (m : RankFourFixedFreeMark b E) (i : Fin 2) :
    m.reflect i ∈ m.S.inl.range := by
  rw [m.S.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, reflect, map_mul, map_inv, m.htx,
    mul_inv_cancel]

private abbrev RankFourFixedFreeCode (N : Type*) :=
  ((Fin 2 × Fin 2) → N) × (Fin 2 → N) × (Fin 2 → N) × (Fin 2 → N)

private noncomputable def RankFourFixedFreeMark.code (m : RankFourFixedFreeMark b E)
    (z : Fin 2 → RankFourFrattiniModel b) : RankFourFixedFreeCode (RankFourFrattiniModel b) :=
  (fun i => m.S.conjAct (m.x i.1) (z i.2),
    fun i => Function.invFun m.S.inl (m.x i ^ 2),
    fun i => Function.invFun m.S.inl (m.cross i),
    fun i => Function.invFun m.S.inl (m.reflect i))

private theorem card_rankFourFixedFreeCode (b : Bool) :
    Nat.card (RankFourFixedFreeCode (RankFourFrattiniModel b)) = 2 ^ 40 := by
  simp only [RankFourFixedFreeCode, Nat.card_prod, Nat.card_fun, Nat.card_fin,
    card_rankFourFrattiniFixed]
  decide +kernel

private theorem markedDihedralClasses_eq_of_code_eq {E' : FiniteGrp.{0}}
    (m : RankFourFixedFreeMark b E) (n : RankFourFixedFreeMark b E')
    (z : Fin 2 → RankFourFrattiniModel b)
    (hz : closure (Set.range z ∪ Set.range (rankFourFrattiniRotation b ∘ z)) = ⊤)
    (he : m.code z = n.code z) : cls E = cls E' := by
  let a := rankFourFrattiniRotation b
  let r : MulAut m.core := m.ψ (.r 1)
  let s : MulAut n.core := n.ψ (.r 1)
  have hr : r ^ 3 = 1 := by
    change m.ψ (.r 1) ^ 3 = 1
    rw [← map_pow, show (DihedralGroup.r (1 : ZMod 3)) ^ 3 = 1 by decide, map_one]
  have hs : s ^ 3 = 1 := by
    change n.ψ (.r 1) ^ 3 = 1
    rw [← map_pow, show (DihedralGroup.r (1 : ZMod 3)) ^ 3 = 1 by decide, map_one]
  have har : a ^ 3 = 1 := by
    apply MulEquiv.ext
    intro k
    apply m.S.inl_injective
    have h := DFunLike.congr_fun hr (m.S.inl k)
    change r (r (r (m.S.inl k))) = m.S.inl k at h
    change m.S.inl (a (a (a k))) = m.S.inl k
    have hR (k : RankFourFrattiniModel b) : r (m.S.inl k) = m.S.inl (a k) := m.hr k
    simpa only [hR] using h
  have haf : ∀ k, a k = k → k = 1 := by
    intro k hk
    apply m.S.inl_injective
    rw [map_one]
    exact m.hf _ ((m.hr k).trans (congrArg m.S.inl hk))
  have ha (i : Fin 2) : m.S.conjAct (m.x i) = n.S.conjAct (n.x i) :=
    lift_conjAct_eq_of_rotation_seeds m.S n.S r s a har haf m.hr n.hr
      (commute_apply_of_fixed_free_cube r hr m.hf) (commute_apply_of_fixed_free_cube s hs n.hf)
      z hz (m.x i) (n.x i) (fun j => congrFun (congrArg Prod.fst he) (i, j))
  have hsq (i : Fin 2) : ((m.x i, n.x i) : m.core × n.core) ^ 2 ∈
      (m.S.inl.prod n.S.inl).range := by
    have h := congrFun (congrArg (Prod.fst ∘ Prod.snd) he) i
    refine ⟨Function.invFun m.S.inl (m.x i ^ 2), Prod.ext ?_ ?_⟩
    · exact Function.invFun_eq (m.square_mem i)
    · change n.S.inl (Function.invFun m.S.inl (m.x i ^ 2)) = n.x i ^ 2
      rw [show Function.invFun m.S.inl (m.x i ^ 2) = Function.invFun n.S.inl (n.x i ^ 2) from h]
      exact Function.invFun_eq (n.square_mem i)
  have hc (i : Fin 2) : (m.cross i, n.cross i) ∈ (m.S.inl.prod n.S.inl).range := by
    have h := congrFun (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) he) i
    refine ⟨Function.invFun m.S.inl (m.cross i), Prod.ext ?_ ?_⟩
    · exact Function.invFun_eq (m.cross_mem i)
    · change n.S.inl (Function.invFun m.S.inl (m.cross i)) = n.cross i
      rw [show Function.invFun m.S.inl (m.cross i) = Function.invFun n.S.inl (n.cross i) from h]
      exact Function.invFun_eq (n.cross_mem i)
  have ht (i : Fin 2) : (m.reflect i, n.reflect i) ∈ (m.S.inl.prod n.S.inl).range := by
    have h := congrFun (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) he) i
    refine ⟨Function.invFun m.S.inl (m.reflect i), Prod.ext ?_ ?_⟩
    · exact Function.invFun_eq (m.reflect_mem i)
    · change n.S.inl (Function.invFun m.S.inl (m.reflect i)) = n.reflect i
      rw [show Function.invFun m.S.inl (m.reflect i) = Function.invFun n.S.inl (n.reflect i) from h]
      exact Function.invFun_eq (n.reflect_mem i)
  obtain ⟨v⟩ := rankFourFixedFreeDihedralEquiv_of_seed_data m.S n.S m.ψ n.ψ
    m.hf n.hf a rankFourFrattiniReflection m.hr n.hr m.ht n.ht
    rankFourDihedralQuotientGenerator card_markQuotient closure_rankFourDihedralQuotientGenerator
    m.x n.x m.hq n.hq ha hsq (hc 0) (hc 1) ht
  exact (cls_eq_iff _ _).2 ⟨m.iso.trans (v.trans n.iso.symm)⟩

private theorem gWith_fixedFreeMarkedRankFour_le (b : Bool) :
    gWith (fun E => Nonempty (RankFourFixedFreeMark b E)) 1536 ≤ 2 ^ 40 := by
  classical
  let X := classesWith (fun E => Nonempty (RankFourFixedFreeMark b E)) 1536
  have hrep (x : X) : ∃ E : FiniteGrp.{0}, Nonempty (RankFourFixedFreeMark b E) ∧ cls E = x.val := by
    obtain ⟨E, ⟨_, hE⟩, he⟩ := x.property
    exact ⟨E, hE, he⟩
  choose G hG hcls using hrep
  obtain ⟨z, hz⟩ := exists_rank_four_frattini_orbit_generators b
  let m (x : X) := Classical.choice (hG x)
  let code (x : X) := (m x).code z
  have hi : Function.Injective code := by
    intro x y he
    apply Subtype.ext
    exact (hcls x).symm.trans ((markedDihedralClasses_eq_of_code_eq (m x) (m y) z hz he).trans
      (hcls y))
  exact (Nat.card_le_card_of_injective code hi).trans_eq (card_rankFourFixedFreeCode b)

/-- At most two Frattini models and forty binary digits per model are needed
to count the rank-four fixed-free split dihedral branch. -/
theorem gWith_rank_four_fixed_free_dihedral_core1536_le :
    gWith HasRankFourFixedFreeDihedralCore1536 1536 ≤ 2 ^ 41 := by
  let P (b : Bool) (E : FiniteGrp.{0}) := Nonempty (RankFourFixedFreeMark b E)
  have h := Higman.gWith_le_sum_of_order_cover P
    (n := 1536) (fun E _ hE => rankFourFixedFreeDihedralMark_cover E hE)
  calc
    _ ≤ ∑ b : Bool, gWith (P b) 1536 := h
    _ ≤ ∑ _ : Bool, 2 ^ 40 := Finset.sum_le_sum fun b _ => gWith_fixedFreeMarkedRankFour_le b
    _ = _ := by decide +kernel

end Erdos1160

/-- info: 'Erdos1160.gWith_rank_four_fixed_free_dihedral_core1536_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_rank_four_fixed_free_dihedral_core1536_le
