module

public import Erdos1160.BinaryActionNormalize
public import Erdos1160.CoupledActiveExtension
public import Erdos1160.ElementaryBinaryWordChart
public import Erdos1160.NormalSylowTwoNoncentralRankSplit
public import Erdos1160.OrderFourAndSix
public import Erdos1160.OrderFourInvolutionConjugacy
public import Erdos1160.RankSevenFrattiniAction

@[expose] public section

open CategoryTheory GroupExtension Finset Subgroup

namespace Erdos1160

/-- A rank-seven kernel whose Frattini subgroup is noncentral. -/
def RankSevenNoncentralFrattini (P : FiniteGrp.{0}) : Prop :=
  Group.rank P = 7 ∧ ¬ frattini P ≤ center P

/-- A marked binary extension whose first lift induces the specified action
and whose other lifts act trivially on the kernel. -/
def RankSevenActionChart (N : Type) [CommGroup N] (α : MulAut N) (P : FiniteGrp.{0}) : Prop :=
  ∃ (S : GroupExtension N P RankSevenBinaryQuotient) (x : Fin 7 → P),
    Function.Bijective (elementaryExtensionWord S x) ∧
    S.conjAct (x 0) = α ∧ ∀ i ≠ 0, S.conjAct (x i) = 1

private theorem rank_seven_action_chart_cover {N : Type} [CommGroup N] [Finite N]
    (hN : Nat.card N = 4) (P : FiniteGrp.{0}) (hP : Nat.card P = 512)
    (hr : RankSevenNoncentralFrattini P) (u : N ≃* frattini P) :
    ∃ α : {a : MulAut N // a ^ 2 = 1 ∧ a ≠ 1}, RankSevenActionChart N α.val P := by
  obtain ⟨S, hS⟩ := order512_rank_seven_frattini_extension P hP hr.1 u
  let φ := S.quotientActionOfCommKernel
  have hφ := rank_seven_binary_action_range_card hN φ (frattini_extension_action_ne_one S hS hr.2)
  obtain ⟨e, α, ha, ha2, hfirst, hrest⟩ := exists_single_active_binary_action 6 φ hφ
  choose x hx using fun i : Fin 7 => S.rightHom_surjective (e (rankSevenVector i))
  let T := remarkExtensionQuotient S e.symm
  have hT (i : Fin 7) : T.rightHom (x i) = Multiplicative.ofAdd (Pi.single i 1) := by
    change e.symm (S.rightHom (x i)) = _
    rw [hx i, e.symm_apply_apply]
    rfl
  have hact (i : Fin 7) : T.conjAct (x i) = φ (e (rankSevenVector i)) := by
    rw [remarkExtensionQuotient_conjAct, S.conjAct_eq_quotientActionOfCommKernel_comp]
    change φ (S.rightHom (x i)) = _
    rw [hx i]
  exact ⟨⟨α, ha2, ha⟩, T, x, elementaryExtensionWord_bijective_of_binary_lifts T x hT,
    (hact 0).trans hfirst, fun i hi => (hact i).trans (hrest i hi)⟩

/-- Changing the kernel coordinates conjugates its active action and keeps
the ordered-word coordinates bijective. -/
theorem rankSevenActionChart_conj {N : Type} [CommGroup N] {P : FiniteGrp.{0}} {α : MulAut N}
    (e : MulAut N) (h : RankSevenActionChart N α P) :
    RankSevenActionChart N ((MulAut.conj e) α) P := by
  obtain ⟨S, x, hword, hactive, hpassive⟩ := h
  let T := changeKernel e.symm S
  let w : N × OrderedExtensionWords (Fin 7) ≃ N × OrderedExtensionWords (Fin 7) :=
    Equiv.prodCongr e.symm.toEquiv (Equiv.refl _)
  have htw : Function.Bijective (elementaryExtensionWord T x) :=
    show Function.Bijective ((elementaryExtensionWord S x) ∘ w) from hword.comp w.bijective
  have hact (p : P) : T.conjAct p = (MulAut.conj e) (S.conjAct p) := by
    ext a
    apply T.inl_injective
    rw [T.inl_conjAct_comm]
    change p * S.inl (e.symm a) * p⁻¹ = S.inl (e.symm ((MulAut.conj e) (S.conjAct p) a))
    simp only [MulAut.conj_apply, MulAut.mul_apply, MulAut.inv_apply, e.symm_apply_apply]
    exact (S.inl_conjAct_comm (e := p) (n := e.symm a)).symm
  exact ⟨T, x, htw, (hact (x 0)).trans (congrArg (MulAut.conj e) hactive), fun i hi => by
    rw [hact, hpassive i hi, map_one]⟩

private theorem rank_seven_action_chart_family_le (N : Type) [CommGroup N] [Finite N]
    (hN : Nat.card N = 4) (B : ℕ)
    (hB : ∀ α : MulAut N, α ≠ 1 → gWith (RankSevenActionChart N α) 512 ≤ B) :
    gWith (fun P => ∃ α : {a : MulAut N // a ^ 2 = 1 ∧ a ≠ 1}, RankSevenActionChart N α.val P)
      512 ≤ B := by
  let I := {a : MulAut N // a ^ 2 = 1 ∧ a ≠ 1}
  by_cases hI : Nonempty I
  · obtain ⟨i⟩ := hI
    have hcover : classesWith (fun P => ∃ α : I, RankSevenActionChart N α.val P) 512 ⊆
        classesWith (RankSevenActionChart N i.val) 512 := by
      rintro _ ⟨P, ⟨hP, j, hchart⟩, rfl⟩
      obtain ⟨e, he⟩ := isConj_iff.mp
        (isConj_nonidentity_involutive_mulAut_order_four hN
          j.property.2 i.property.2 j.property.1 i.property.1)
      have he' : (MulAut.conj e) j.val = i.val := he
      exact ⟨P, ⟨hP, he' ▸ rankSevenActionChart_conj e hchart⟩, rfl⟩
    exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans (hB i.val i.property.2)
  · have he : classesWith (fun P => ∃ α : I, RankSevenActionChart N α.val P) 512 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨_, ⟨_, i, _⟩, _⟩
      exact hI ⟨i⟩
    change (classesWith (fun P => ∃ α : I, RankSevenActionChart N α.val P) 512).ncard ≤ B
    rw [he, Set.ncard_empty]
    exact Nat.zero_le _

/-- One involutory action per kernel model suffices to count the rank-seven
noncentral Frattini family. -/
theorem order512_rank_seven_noncentral_frattini_le_of_chart_bound (B : ℕ)
    (hB : ∀ (N : Type) [CommGroup N] [Finite N], Nat.card N = 4 → ∀ α : MulAut N, α ≠ 1 →
      gWith (RankSevenActionChart N α) 512 ≤ B) :
    gWith RankSevenNoncentralFrattini 512 ≤ 2 * B := by
  let C := Multiplicative (ZMod 4)
  let K := Multiplicative (ZMod 2 × ZMod 2)
  have hC : Nat.card C = 4 := by simp [C]
  have hK : Nat.card K = 4 := by simp [K]
  let A := classesWith (fun P => ∃ α : {a : MulAut C // a ^ 2 = 1 ∧ a ≠ 1},
    RankSevenActionChart C α.val P) 512
  let D := classesWith (fun P => ∃ α : {a : MulAut K // a ^ 2 = 1 ∧ a ≠ 1},
    RankSevenActionChart K α.val P) 512
  have hcover : classesWith RankSevenNoncentralFrattini 512 ⊆ A ∪ D := by
    rintro _ ⟨P, ⟨hP, hr⟩, rfl⟩
    have hN := order512_rank_seven_frattini_card P hP hr.1
    rcases order_four_models (frattini P) hN with hu | hu
    · obtain ⟨u⟩ := hu
      exact Or.inl ⟨P, ⟨hP, rank_seven_action_chart_cover hC P hP hr u.symm⟩, rfl⟩
    · obtain ⟨u⟩ := hu
      exact Or.inr ⟨P, ⟨hP, rank_seven_action_chart_cover hK P hP hr u.symm⟩, rfl⟩
  have hA : A.Finite := classesWith_finite _ _
  have hD : D.Finite := classesWith_finite _ _
  have h₁ := rank_seven_action_chart_family_le C hC B (hB C hC)
  have h₂ := rank_seven_action_chart_family_le K hK B (hB K hK)
  calc
    _ ≤ (A ∪ D).ncard := Set.ncard_le_ncard hcover (hA.union hD)
    _ ≤ A.ncard + D.ncard := Set.ncard_union_le _ _
    _ ≤ B + B := Nat.add_le_add h₁ h₂
    _ = 2 * B := by omega

/-- At order 1536 the rank-seven kernels carry at most forty-one split extension representatives per kernel class. -/
theorem order1536_normal_sylow_two_rank_seven_noncentral_le_of_kernel_bound (B : ℕ)
    (hB : gWith RankSevenNoncentralFrattini 512 ≤ B) :
    gWith (HasNormalSylowTwoKernel RankSevenNoncentralFrattini) 1536 ≤ 41 * B := by
  have h := normal_sylow_two_kernel_classes_le_of_frattini RankSevenNoncentralFrattini 9 41
    (fun P _ hp => by rw [hp.1]; decide +kernel)
  exact h.trans (Nat.mul_le_mul_left 41 hB)

/-- The order-1536 rank-seven normal Sylow two branch with noncentral Frattini subgroup. -/
theorem order1536_normal_sylow_two_rank_seven_noncentral_le :
    gWith (HasNormalSylowTwoKernel RankSevenNoncentralFrattini) 1536 ≤ 1408749273088 := by
  have hK : gWith RankSevenNoncentralFrattini 512 ≤ 2 * 2 ^ 34 := by
    apply order512_rank_seven_noncentral_frattini_le_of_chart_bound
    intro N _ _ hN α hα
    exact gWith_coupled_single_active_seven_lifts_le _ _ hN α hα rankSevenBinaryQuotient_square
      (fun _ _ hp => hp)
  simpa only [show 41 * (2 * 2 ^ 34) = 1408749273088 by decide +kernel] using
    order1536_normal_sylow_two_rank_seven_noncentral_le_of_kernel_bound (2 * 2 ^ 34) hK

/-- At order 1536, the noncentral Frattini family at ranks two through seven is
bounded by the rank-six-and-below family and the verified rank-seven budget. -/
theorem order1536_normal_sylow_two_noncentral_le_rank_six_add :
    gWith (HasNormalSylowTwoKernel (fun P =>
      2 ≤ Group.rank P ∧ Group.rank P ≤ 7 ∧ ¬ frattini P ≤ center P)) 1536 ≤
      1408749273088 + gWith (HasNormalSylowTwoKernel (fun P =>
        2 ≤ Group.rank P ∧ Group.rank P ≤ 6 ∧ ¬ frattini P ≤ center P)) 1536 :=
  (normal_sylow_two_noncentral_frattini_rank_split 1536 7).trans
    (Nat.add_le_add_right order1536_normal_sylow_two_rank_seven_noncentral_le _)

end Erdos1160

/-- info: 'Erdos1160.order1536_normal_sylow_two_rank_seven_noncentral_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1536_normal_sylow_two_rank_seven_noncentral_le

/-- info: 'Erdos1160.order1536_normal_sylow_two_noncentral_le_rank_six_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1536_normal_sylow_two_noncentral_le_rank_six_add
