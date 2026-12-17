module

public import Erdos1160.BinaryActionNormalize
public import Erdos1160.ElementaryBinaryWordChart
public import Erdos1160.ElementaryEightPairActions
public import Erdos1160.RankSevenFrattiniAction
import all Erdos1160.ElementaryEightPairActions

/-!
# Cyclic actions on an elementary Frattini subgroup of order eight

At order 512 and rank six, an elementary Frattini subgroup has dimension three.
When its centralizer has index two, its action has a single active lift.
The involutions of the three-dimensional binary linear group form one
conjugacy class, so the same active automorphism suffices for all charts.
-/

@[expose] public section

open CategoryTheory GroupExtension Subgroup

namespace Erdos1160

/-- The binary quotient used to mark a rank-six group. -/
abbrev RankSixBinaryQuotient := Multiplicative (Fin 6 → ZMod 2)

/-- The elementary abelian kernel of order eight. -/
abbrev ElementaryKernelEight := Multiplicative (Fin 3 → ZMod 2)

/-- The rank-six family with binary Frattini subgroup and cyclic conjugation image. -/
def RankSixElementaryFrattiniIndexTwo (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 6 ∧ Nonempty ((frattini P) ≃* ElementaryKernelEight) ∧
    (centralizer (frattini P : Set P)).index = 2

/-- A marked extension of a six-dimensional binary group with one active lift. -/
def RankSixOneActiveChart (N : Type) [CommGroup N] (α : MulAut N) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N P RankSixBinaryQuotient) (x : Fin 6 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧
    S.conjAct (x 0) = α ∧ ∀ i ≠ 0, S.conjAct (x i) = 1

/-- The rank-six binary quotient is elementary abelian. -/
theorem rankSixBinaryQuotient_square (q : RankSixBinaryQuotient) : q ^ 2 = 1 := by
  apply Multiplicative.toAdd.injective
  funext i
  change ((2 : ℕ) • Multiplicative.toAdd q) i = 0
  rw [two_nsmul]
  exact CharTwo.add_self_eq_zero _

private theorem extension_conjAct_ker_eq_centralizer {N E Q : Type*}
    [Group N] [Group E] [Group Q] (S : GroupExtension N E Q) :
    S.conjAct.ker = centralizer (S.inl.range : Set E) := by
  ext x
  constructor
  · intro hx
    have hα := MonoidHom.mem_ker.mp hx
    apply mem_centralizer_iff.mpr
    intro y hy
    obtain ⟨n, rfl⟩ := MonoidHom.mem_range.mp hy
    have h := S.inl_conjAct_comm (e := x) (n := n)
    rw [hα, MulAut.one_apply] at h
    exact eq_mul_inv_iff_mul_eq.mp h
  · intro hx
    apply MonoidHom.mem_ker.mpr
    ext n
    apply S.inl_injective
    rw [S.inl_conjAct_comm, MulAut.one_apply]
    exact mul_inv_eq_iff_eq_mul.mpr ((mem_centralizer_iff.mp hx) _ ⟨n, rfl⟩).symm

/-- The centralizer index gives the order of the quotient conjugation image. -/
theorem card_extension_commKernel_action_range {N E Q : Type*}
    [CommGroup N] [Group E] [Group Q] (S : GroupExtension N E Q) :
    Nat.card S.quotientActionOfCommKernel.range = (centralizer (S.inl.range : Set E)).index := by
  have hrange : S.conjAct.range = S.quotientActionOfCommKernel.range := by
    rw [S.conjAct_eq_quotientActionOfCommKernel_comp, MonoidHom.range_comp,
      MonoidHom.range_eq_top.mpr S.rightHom_surjective, Subgroup.map_top]
  rw [← hrange, ← index_ker, extension_conjAct_ker_eq_centralizer]

/-- Changes of the kernel coordinates conjugate the active automorphism. -/
theorem rankSixOneActiveChart_conj {N : Type} [CommGroup N] {P : FiniteGrp.{0}} {α : MulAut N}
    (e : MulAut N) (h : RankSixOneActiveChart N α P) :
    RankSixOneActiveChart N (MulAut.conj e α) P := by
  obtain ⟨S, x, hword, ha, hp⟩ := h
  let T := changeKernel e.symm S
  let w : N × OrderedExtensionWords (Fin 6) ≃ N × OrderedExtensionWords (Fin 6) :=
    Equiv.prodCongr e.symm.toEquiv (Equiv.refl _)
  have htw : Function.Bijective (elementaryExtensionWord T x) :=
    show Function.Bijective ((elementaryExtensionWord S x) ∘ w) from hword.comp w.bijective
  have hact (p : P) : T.conjAct p = MulAut.conj e (S.conjAct p) := by
    ext a
    apply T.inl_injective
    rw [T.inl_conjAct_comm]
    change p * S.inl (e.symm a) * p⁻¹ = S.inl (e.symm ((MulAut.conj e) (S.conjAct p) a))
    simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply, e.symm_apply_apply]
    exact (S.inl_conjAct_comm (e := p) (n := e.symm a)).symm
  exact ⟨T, x, htw, (hact (x 0)).trans (congrArg (MulAut.conj e) ha), fun i hi => by
    rw [hact, hp i hi, map_one]⟩

/-- A single involution represents the nonidentity involutions on the
three-dimensional binary kernel. -/
theorem exists_elementary_eight_involution_representative :
    ∃ ρ : MulAut ElementaryKernelEight, ρ ≠ 1 ∧ ρ ^ 2 = 1 ∧
      ∀ α : MulAut ElementaryKernelEight, α ^ 2 = 1 → α ≠ 1 →
        ∃ e : MulAut ElementaryKernelEight, MulAut.conj e α = ρ := by
  let f := MulAut.congr tupleCoordinates.toMultiplicative
  have hne : firstInvolution ≠ 1 := by
    intro h
    have h' := congrArg columns h
    rw [firstInvolution, columns_columnsAut, columns_one] at h'
    exact (by decide +kernel : involutionColumns ≠ identityColumns) h'
  have hsq : firstInvolution ^ 2 = 1 := by
    apply columns_injective
    simp only [pow_two, columns_mul, firstInvolution, columns_columnsAut, columns_one]
    decide +kernel
  refine ⟨f.symm firstInvolution, ?_, ?_, ?_⟩
  · intro h
    apply hne
    simpa only [MulEquiv.apply_symm_apply, map_one] using congrArg f h
  · rw [← map_pow, hsq, map_one]
  · intro α ha hα
    have hf : f α ^ 2 = 1 := by rw [← map_pow, ha, map_one]
    rcases normalize_involution (f α) hf with h | ⟨e, he⟩
    · exact (hα (f.injective (h.trans f.map_one.symm))).elim
    · refine ⟨f.symm e, ?_⟩
      simpa only [MulAut.conj_apply, map_mul, map_inv, MulEquiv.symm_apply_apply] using congrArg f.symm he

private theorem rank_six_elementary_index_two_chart_cover (P : FiniteGrp.{0}) (hP : Nat.card P = 512)
    (hr : RankSixElementaryFrattiniIndexTwo P) :
    ∃ α : MulAut ElementaryKernelEight, α ^ 2 = 1 ∧ α ≠ 1 ∧
      RankSixOneActiveChart ElementaryKernelEight α P := by
  obtain ⟨d, ⟨u⟩, hi⟩ := hr
  have hP' : IsPGroup 2 P := IsPGroup.of_card (n := 9) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hP'
  let e : (P ⧸ frattini P) ≃* RankSixBinaryQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 6 → ZMod 2)
    rw [← d]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hker : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  let φ := S.quotientActionOfCommKernel
  have hφ : Nat.card φ.range = 2 := by
    change Nat.card S.quotientActionOfCommKernel.range = 2
    rw [card_extension_commKernel_action_range, S.range_inl_eq_ker_rightHom, hker]
    exact hi
  obtain ⟨w, α, hα, ha2, hfirst, hrest⟩ := exists_single_active_binary_action 5 φ hφ
  choose x hx using fun i : Fin 6 => S.rightHom_surjective (w (Multiplicative.ofAdd (Pi.single i 1)))
  let T := remarkExtensionQuotient S w.symm
  have hT (i : Fin 6) : T.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1) := by
    change w.symm (S.rightHom (x i)) = _
    rw [hx i, w.symm_apply_apply]
  have hact (i : Fin 6) :
      T.conjAct (x i) = φ (w (Multiplicative.ofAdd (Pi.single i 1))) := by
    rw [remarkExtensionQuotient_conjAct, S.conjAct_eq_quotientActionOfCommKernel_comp]
    change φ (S.rightHom (x i)) = _
    rw [hx i]
  exact ⟨α, ha2, hα, T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hT,
    (hact 0).trans hfirst, fun i hi' => (hact i).trans (hrest i hi')⟩

/-- A single fixed-action chart budget suffices for the elementary rank-six
kernels of order 512 whose Frattini centralizer has index two. -/
theorem rank_six_elementary_index_two_classes_le_of_chart_budget (B : ℕ)
    (hB : ∀ α : MulAut ElementaryKernelEight, α ^ 2 = 1 → α ≠ 1 →
      gWith (RankSixOneActiveChart ElementaryKernelEight α) 512 ≤ B) :
    gWith RankSixElementaryFrattiniIndexTwo 512 ≤ B := by
  obtain ⟨ρ, hρ, hsρ, hrep⟩ := exists_elementary_eight_involution_representative
  have hcover : classesWith RankSixElementaryFrattiniIndexTwo 512 ⊆
      classesWith (RankSixOneActiveChart ElementaryKernelEight ρ) 512 := by
    rintro _ ⟨P, ⟨hP, hr⟩, rfl⟩
    obtain ⟨α, ha, hα, hchart⟩ := rank_six_elementary_index_two_chart_cover P hP hr
    obtain ⟨e, he⟩ := hrep α ha hα
    exact ⟨P, ⟨hP, he ▸ rankSixOneActiveChart_conj e hchart⟩, rfl⟩
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans (hB ρ hsρ hρ)

end Erdos1160

/-- info: 'Erdos1160.rank_six_elementary_index_two_classes_le_of_chart_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.rank_six_elementary_index_two_classes_le_of_chart_budget
