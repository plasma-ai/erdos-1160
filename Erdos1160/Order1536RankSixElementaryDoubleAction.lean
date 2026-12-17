module

public import Erdos1160.BinaryActionFour
public import Erdos1160.CharacteristicIndexFourSylowThree
public import Erdos1160.ElementaryEightTwoActiveRepresentatives
public import Erdos1160.Order1536RankSixElementaryCyclic
public import Erdos1160.TwoActiveElementaryExtension
import all Erdos1160.Order1536RankSixElementaryCyclic
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Rank-six elementary Frattini kernels with action image of order four

The two active involutions cannot have the same fixed plane. The surviving
pair fixes two common elements, so the normalized chart has twenty-nine bits.
-/

@[expose] public section

open GroupExtension Subgroup

namespace Erdos1160

/-- Rank-six kernels with elementary Frattini subgroup and centralizer of index four. -/
def RankSixElementaryFrattiniIndexFour (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 6 ∧ Nonempty ((frattini P) ≃* ElementaryKernelEight) ∧
    (centralizer (frattini P : Set P)).index = 4

private abbrev basisVector (i : Fin 6) : RankSixBinaryQuotient :=
  Multiplicative.ofAdd (Pi.single i 1)

private def secondCoordinate : (Fin 6 → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.proj 1

private def markSecondByFirst : RankSixBinaryQuotient ≃* RankSixBinaryQuotient :=
  (LinearEquiv.transvection (f := secondCoordinate) (v := Pi.single 0 1)
    (by
      change (Pi.single (0 : Fin 6) 1 : Fin 6 → ZMod 2) 1 = 0
      rw [Pi.single_eq_of_ne (by decide : (1 : Fin 6) ≠ 0)])).toAddEquiv.toMultiplicative

private theorem markSecondByFirst_apply (i : Fin 6) :
    markSecondByFirst (basisVector i) =
      if i = 1 then basisVector i * basisVector 0 else basisVector i := by
  apply Multiplicative.toAdd.injective
  change Pi.single i 1 + secondCoordinate (Pi.single i 1) • Pi.single 0 1 = _
  by_cases hi : i = 1
  · subst i
    rw [ite_eq_left rfl]
    change Pi.single (1 : Fin 6) 1 + (Pi.single (1 : Fin 6) 1 : Fin 6 → ZMod 2) 1 • Pi.single 0 1 =
      Pi.single 1 1 + Pi.single 0 1
    rw [Pi.single_eq_same, one_smul]
  · rw [ite_eq_right hi]
    change Pi.single i 1 + (Pi.single i 1 : Fin 6 → ZMod 2) 1 • Pi.single 0 1 = Pi.single i 1
    rw [Pi.single_eq_of_ne (Ne.symm hi), zero_smul, add_zero]

set_option maxHeartbeats 800000 in
private theorem exists_normalized_rank_six_four_chart (ρ : MulAut ElementaryKernelEight)
    (σ : Fin 2 → MulAut ElementaryKernelEight) (hρ : ρ ≠ 1) (hρ2 : ρ ^ 2 = 1)
    (hplane : ∀ z, ρ z = z ↔ σ 1 z = z)
    (hrep : ∀ α β : MulAut ElementaryKernelEight,
      α ^ 2 = 1 → β ^ 2 = 1 → α ≠ 1 → β ≠ 1 → β ≠ α → Commute α β →
      ∃ (e : MulAut ElementaryKernelEight) (i : Fin 2),
        MulAut.conj e α = ρ ∧ (MulAut.conj e β = σ i ∨ MulAut.conj e β = ρ * σ i))
    (P : FiniteGrp.{0}) (hP : Nat.card P = 512) (h : RankSixElementaryFrattiniIndexFour P) :
    ∃ (T : GroupExtension ElementaryKernelEight P RankSixBinaryQuotient) (x : Fin 6 → P),
      Function.Bijective (elementaryExtensionWord T x) ∧
        T.conjAct (x 0) = ρ ∧ T.conjAct (x 1) = σ 0 ∧
        ∀ i : Fin 6, i ≠ 0 → i ≠ 1 → T.conjAct (x i) = 1 := by
  obtain ⟨d, ⟨u⟩, hi⟩ := h
  have hp : IsPGroup 2 P := IsPGroup.of_card (n := 9) hP
  obtain ⟨v⟩ := frattini_binary_coordinates hp
  let e : (P ⧸ frattini P) ≃* RankSixBinaryQuotient := by
    change (P ⧸ frattini P) ≃* Multiplicative (Fin 6 → ZMod 2)
    rw [← d]
    exact v
  let S := changeKernel u.symm (extensionOfQuotient (frattini P) e)
  have hker : S.rightHom.ker = frattini P := by
    change (e.toMonoidHom.comp (QuotientGroup.mk' (frattini P))).ker = _
    rw [MonoidHom.ker_comp_of_injective _ _ e.injective, QuotientGroup.ker_mk']
  let φ := S.quotientActionOfCommKernel
  have hφ : Nat.card φ.range = 4 := by
    change Nat.card S.quotientActionOfCommKernel.range = 4
    rw [card_extension_commKernel_action_range, S.range_inl_eq_ker_rightHom, hker]
    exact hi
  obtain ⟨w, α, β, hα, hβ, hne, hα2, hβ2, hfirst, hsecond, hrest⟩ :=
    exists_two_active_binary_action 4 φ hφ
  have hcomm : Commute α β := by
    show α * β = β * α
    rw [← hfirst, ← hsecond]
    rw [← map_mul φ, ← map_mul φ, mul_comm (w (basisVector 0)) (w (basisVector 1))]
  obtain ⟨a, j, haj, hb⟩ := hrep α β hα2 hβ2 hα hβ hne.symm hcomm
  let ψ := (MulAut.conj a).toMonoidHom.comp (φ.comp w.toMonoidHom)
  have h0 : ψ (basisVector 0) = ρ := by
    change MulAut.conj a (φ (w (basisVector 0))) = ρ
    rw [hfirst]
    exact haj
  have h1 : ψ (basisVector 1) = σ j ∨ ψ (basisVector 1) = ρ * σ j := by
    change MulAut.conj a (φ (w (basisVector 1))) = σ j ∨
      MulAut.conj a (φ (w (basisVector 1))) = ρ * σ j
    rw [hsecond]
    exact hb
  have hp' (i : Fin 6) (hi0 : i ≠ 0) (hi1 : i ≠ 1) : ψ (basisVector i) = 1 := by
    have hi' : 2 ≤ i.val := by omega
    change MulAut.conj a (φ (w (basisVector i))) = 1
    rw [hrest i hi', map_one]
  have hmarked : ∃ w' : RankSixBinaryQuotient ≃* RankSixBinaryQuotient,
      ψ (w' (basisVector 0)) = ρ ∧ ψ (w' (basisVector 1)) = σ j ∧
      ∀ i : Fin 6, i ≠ 0 → i ≠ 1 → ψ (w' (basisVector i)) = 1 := by
    rcases h1 with hj | hj
    · exact ⟨MulEquiv.refl _, h0, hj, hp'⟩
    · refine ⟨markSecondByFirst, ?_, ?_, fun i hi0 hi1 => ?_⟩
      · rw [markSecondByFirst_apply, ite_eq_right (by decide : (0 : Fin 6) ≠ 1), h0]
      · rw [markSecondByFirst_apply, ite_eq_left rfl, mul_comm (basisVector 1) (basisVector 0),
          map_mul, h0, hj, ← mul_assoc, ← pow_two, hρ2, one_mul]
      · rw [markSecondByFirst_apply, ite_eq_right hi1]
        exact hp' i hi0 hi1
  obtain ⟨w', hw0, hw1, hwp⟩ := hmarked
  let V := changeKernel a.symm S
  let U := w'.trans w
  let T := remarkExtensionQuotient V U.symm
  choose x hx using fun i : Fin 6 => S.rightHom_surjective (U (basisVector i))
  have hT (i : Fin 6) : T.rightHom (x i) = basisVector i := by
    change U.symm (S.rightHom (x i)) = _
    rw [hx i, U.symm_apply_apply]
  have hact (p : P) : V.conjAct p = MulAut.conj a (S.conjAct p) := by
    apply MulEquiv.ext
    intro z
    apply V.inl_injective
    rw [V.inl_conjAct_comm]
    change p * S.inl (a.symm z) * p⁻¹ = S.inl (a.symm ((MulAut.conj a) (S.conjAct p) z))
    simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply, a.symm_apply_apply]
    exact (S.inl_conjAct_comm (e := p) (n := a.symm z)).symm
  have hTx (i : Fin 6) : T.conjAct (x i) = ψ (w' (basisVector i)) := by
    rw [remarkExtensionQuotient_conjAct, hact, S.conjAct_eq_quotientActionOfCommKernel_comp]
    change MulAut.conj a (φ (S.rightHom (x i))) =
      MulAut.conj a (φ (U (basisVector i)))
    exact congrArg (fun q => MulAut.conj a (φ q)) (hx i)
  have hchart := elementaryExtensionWord_bijective_of_binary_lifts T x hT
  have hx₀ := (hTx 0).trans hw0
  have hx₁ := (hTx 1).trans hw1
  have hxP : ∀ i : Fin 6, i ≠ 0 → i ≠ 1 → T.conjAct (x i) = 1 :=
    fun i hi0 hi1 => (hTx i).trans (hwp i hi0 hi1)
  have hj : j ≠ 1 := by
    intro hj
    have hx₁' : T.conjAct (x 1) = σ 1 := by simpa only [hj] using hx₁
    let W : Subgroup ElementaryKernelEight := ρ.toMonoidHom.eqLocus (MonoidHom.id _)
    have hfix : ∀ i, T.conjAct (x i) = 1 ∨
        ∀ z : ElementaryKernelEight, z ∈ W ↔ T.conjAct (x i) z = z := by
      intro i
      by_cases hi0 : i = 0
      · subst i
        right
        intro z
        rw [hx₀]
        exact Iff.rfl
      · by_cases hi1 : i = 1
        · subst i
          right
          intro z
          rw [hx₁']
          exact hplane z
        · exact Or.inl (hxP i hi0 hi1)
    have hFr : T.inl.range = frattini P := by
      change ((S.inl).comp a.symm.toMonoidHom).range = _
      rw [MonoidHom.range_comp, MonoidHom.range_eq_top.mpr a.symm.surjective,
        Subgroup.map_top, S.range_inl_eq_ker_rightHom, hker]
    have htop := common_fixed_subgroup_eq_top_of_frattini_chart T x W hp hFr
      elementaryKernelEight_square rankSixBinaryQuotient_square hchart hfix
      ⟨0, fun h => hρ (hx₀.symm.trans h)⟩
    apply hρ
    apply MulEquiv.ext
    intro z
    have hz : z ∈ W := htop ▸ mem_top z
    exact hz
  have hj0 : j = 0 := by
    have hjv : j.val ≠ 1 := fun h => hj (Fin.ext h)
    apply Fin.ext
    omega
  exact ⟨T, x, hchart, hx₀, by simpa only [hj0] using hx₁, hxP⟩

/-- The order-512 kernel budget for rank six and elementary action image of order four. -/
theorem order512_rank_six_elementary_index_four_classes_le :
    gWith RankSixElementaryFrattiniIndexFour 512 ≤ 2 ^ 29 := by
  obtain ⟨ρ, σ, hρ, hρ2, hσ, hcommon, hplane, hrep⟩ :=
    exists_elementary_eight_two_active_representatives
  exact gWith_normalized_elementary_two_active_six_lifts_le _ _
    elementaryKernelEight_card elementaryKernelEight_square ρ (σ 0) hρ hρ2 (hσ 0)
    (hcommon 0) rankSixBinaryQuotient_square
    (exists_normalized_rank_six_four_chart ρ σ hρ hρ2 hplane hrep)

/-- A rank-six elementary Frattini kernel with conjugation image of order four
contributes at most fourteen split extension representatives per kernel class. -/
theorem normal_sylow_two_order1536_rank_six_elementary_index_four_le :
    gWith (HasNormalSylowTwoKernel RankSixElementaryFrattiniIndexFour) 1536 ≤ 7516192768 := by
  have h := normal_sylow_two_kernel_classes_le_of_sylow_three RankSixElementaryFrattiniIndexFour
    9 14 (fun P hP h => by
      let C := centralizer (frattini P : Set P)
      let : C.Characteristic := inferInstance
      have hΦ : frattini P ≤ C := by
        obtain ⟨u⟩ := h.2.1
        intro x hx
        apply mem_centralizer_iff.mpr
        intro y hy
        exact congrArg Subtype.val (u.injective (show
          u (⟨y, hy⟩ * ⟨x, hx⟩) = u (⟨x, hx⟩ * ⟨y, hy⟩) by
            rw [map_mul, map_mul, mul_comm]))
      let S : Sylow 3 (MulAut P) := default
      have hS := card_sylow_three_mulAut_rank_six_le_twenty_seven_of_characteristic_index_four
        (IsPGroup.of_card hP) h.1 C h.2.2 hΦ S
      exact ⟨S, (Nat.div_le_div_right (Nat.add_le_add_right hS 1)).trans_eq (by decide)⟩)
  exact h.trans (Nat.mul_le_mul_left 14 order512_rank_six_elementary_index_four_classes_le)

end Erdos1160

/-- info: 'Erdos1160.normal_sylow_two_order1536_rank_six_elementary_index_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.normal_sylow_two_order1536_rank_six_elementary_index_four_le
