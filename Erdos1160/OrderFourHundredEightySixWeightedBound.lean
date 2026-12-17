module

public import Erdos1160.OrderFourHundredEightySixRankBound
public import Erdos1160.OrderTwoHundredFortyThreeSharp
public import Erdos1160.RestrictedKernelCount

import Erdos1160.CentralPrimeSubgroup
import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.OrderTwoHundredFortyThreeAbelianCount
import Erdos1160.OrderTwoHundredFortyThreeCentralQuotient
import Erdos1160.SplitActionCount
import Erdos1160.TernaryFrattiniRank
import Erdos1160.TernarySylowTwoInvolutions
import Erdos1160.TernarySylowTwoMatrices
import all Erdos1160.TwiceOddOrderCount
import all Erdos1160.OrderOneHundredEightNormalBound

/-!
# Weighting the order-243 kernels by their generator rank
-/

@[expose] public section

open CategoryTheory Equiv Finset

namespace Erdos1160

private abbrev ThreeGL (d : ℕ) := Matrix.GeneralLinearGroup (Fin d) (ZMod 3)

private theorem ternary_sylow_two_squares_le_twelve {d : ℕ} (hd : d ≤ 3)
    [Fact (Nat.Prime 2)] (S : Sylow 2 (ThreeGL d)) :
    Nat.card {s : S // s ^ 2 = 1} ≤ 12 := by
  by_cases h : d ≤ 1
  · exact ((Finite.card_subtype_le _).trans
      ((Finite.card_subtype_le _).trans (card_ternary_gl_le_two_of_dim_le_one d h))).trans (by decide)
  interval_cases d
  · obtain ⟨T, _, hT⟩ := exists_sylow_two_ternary_two
    exact ((card_square_eq_one_congr (S.equiv T)).trans hT).le.trans (by decide)
  · obtain ⟨T, _, hT⟩ := exists_sylow_two_ternary_three
    exact ((card_square_eq_one_congr (S.equiv T)).trans hT).le

private theorem card_frattini_quotient_order243 (N : FiniteGrp.{0}) (hN : Nat.card N = 243) :
    Nat.card (N ⧸ frattini N) = 3 ^ Group.rank N := by
  have h3 : IsPGroup 3 N := IsPGroup.of_card (n := 5) hN
  obtain ⟨e⟩ := frattini_ternary_coordinates_rank h3
  rw [Nat.card_congr e.toEquiv]
  change Nat.card (Fin (Group.rank N) → ZMod 3) = 3 ^ Group.rank N
  rw [Nat.card_fun, Nat.card_fin, Nat.card_zmod]

private theorem rank_le_five_of_order243 (N : FiniteGrp.{0}) (hN : Nat.card N = 243) :
    Group.rank N ≤ 5 := by
  have hdiv := (frattini N).card_quotient_dvd_card
  rw [card_frattini_quotient_order243 N hN, show Nat.card N = 3 ^ 5 from hN] at hdiv
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 3)).mp hdiv

private theorem rank_four_order243_le :
    gWith (fun N => Group.rank N = 4) 243 ≤ 2244 := by
  let R (N : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = 81 ∧ IsAbelian Q ∧
    HasCentralExtension CentralKernelThree Q N
  have hsub : classesWith (fun N => Group.rank N = 4) 243 ⊆ classesWith R 243 := by
    rintro _ ⟨N, ⟨hN, hrank⟩, rfl⟩
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let P := frattini N
    let Q := FiniteGrp.of (N ⧸ P)
    have hQ : Nat.card Q = 81 := by
      change Nat.card (N ⧸ frattini N) = 81
      rw [card_frattini_quotient_order243 N hN, hrank]
      decide
    have hP : Nat.card P = 3 := by
      have h := P.card_mul_index
      change Nat.card P * P.index = Nat.card N at h
      rw [P.index_eq_card, hN] at h
      change Nat.card P * Nat.card Q = 243 at h
      rw [hQ] at h
      omega
    have h3 : IsPGroup 3 N := IsPGroup.of_card (n := 5) hN
    obtain ⟨Z, hZ, hcenter, hZP⟩ := exists_central_prime_le_normal h3 P (hP ▸ dvd_rfl)
    have hZeq : Z = P := Subgroup.eq_of_le_of_card_ge hZP (by rw [hP, hZ])
    have hcentral : P ≤ Subgroup.center N := hZeq ▸ hcenter
    obtain ⟨e⟩ := frattini_ternary_coordinates_rank h3
    let eQ : Q ≃* Multiplicative (Fin (Group.rank N) → ZMod 3) := e
    have hcomm : IsAbelian Q := fun a b => eQ.injective (by rw [map_mul, map_mul, mul_comm])
    let u : P ≃* CentralKernelThree := mulEquivOfPrimeCardEq hP (by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
    let hExt := extensionOfQuotient P (MulEquiv.refl (N ⧸ P))
    refine ⟨N, ⟨hN, Q, hQ, hcomm, changeKernel u.symm hExt, fun x y => ?_⟩, rfl⟩
    exact (Subgroup.mem_center_iff.mp (hcentral (u.symm x).property) y).symm
  exact (Set.ncard_le_ncard hsub (classesWith_finite R 243)).trans
    gWith_order243_abelian_central_quotient_le

private theorem rank_five_order243_le :
    gWith (fun N => Group.rank N = 5) 243 ≤ 1 := by
  let K := FiniteGrp.of (Multiplicative (Fin 5 → ZMod 3))
  have hsub : classesWith (fun N => Group.rank N = 5) 243 ⊆ {cls K} := by
    rintro _ ⟨N, ⟨hN, hrank⟩, rfl⟩
    have h3 : IsPGroup 3 N := IsPGroup.of_card (n := 5) hN
    obtain ⟨e⟩ := frattini_ternary_coordinates_rank h3
    let q := QuotientGroup.mk' (frattini N)
    have hqcard : Nat.card (N ⧸ frattini N) = 243 := by
      rw [card_frattini_quotient_order243 N hN, hrank]
      decide
    have hq : Function.Bijective q := (Nat.bijective_iff_surjective_and_card q).mpr
      ⟨QuotientGroup.mk'_surjective _, hN.trans hqcard.symm⟩
    let u : (Fin (Group.rank N) → ZMod 3) ≃+ (Fin 5 → ZMod 3) :=
      { Equiv.piCongrLeft' (fun _ => ZMod 3) (finCongr hrank) with map_add' := fun _ _ => rfl }
    let f : N ⧸ frattini N ≃* K := e.trans u.toMultiplicative
    exact Set.mem_singleton_iff.mpr ((cls_eq_iff N K).mpr ⟨(MulEquiv.ofBijective q hq).trans f⟩)
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

private abbrev BinaryTwo := FiniteGrp.of (Multiplicative (ZMod 2))

private theorem order486_split_fixed_kernel_le (N : FiniteGrp.{0}) (hN : Nat.card N = 243) (B : ℕ)
    (hB : ∀ S : Sylow 2 (ThreeGL (Group.rank N)), Nat.card {s : S // s ^ 2 = 1} ≤ B) :
    gWith (HasSplitPresentation N BinaryTwo) 486 ≤ B := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Finite (MulAut N) := Finite.of_injective (fun f : MulAut N => (f : N → N)) DFunLike.coe_injective
  let S : Sylow 2 (MulAut N) := default
  have h3 : IsPGroup 3 N := IsPGroup.of_card (n := 5) hN
  obtain ⟨e⟩ := frattini_ternary_coordinates_rank h3
  obtain ⟨T, f, hf⟩ := frattini_sylow_two_gl_embedding h3 S e
  have hsq := (card_square_one_le_of_injective f hf).trans (hB T)
  have hQ : IsPGroup 2 BinaryTwo := IsPGroup.of_card (n := 1) (by
    change Nat.card (Multiplicative (ZMod 2)) = _
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    rfl)
  let : Finite (BinaryTwo →* S) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  exact gWith_split_le_of_representatives N BinaryTwo 486 B
    ⟨BinaryTwo →* S, inferInstance, S.toSubgroup.subtype.comp, card_order_two_homs_le.trans hsq,
      exists_sylow_action_representatives hQ S⟩

private def rankBin : Fin 3 → FiniteGrp.{0} → Prop :=
  ![fun N => Group.rank N ≤ 3, fun N => Group.rank N = 4, fun N => Group.rank N = 5]

private def splitFamily (i : Fin 3) (G : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = 243 ∧ rankBin i N ∧ HasSplitPresentation N BinaryTwo G

private def actionCap : Fin 3 → ℕ := ![12, 52, 104]

private def kernelCap : Fin 3 → ℕ := ![10020, 2244, 1]

private theorem cover_rank_bins : g 486 ≤ ∑ i : Fin 3, gWith (splitFamily i) 486 := by
  have hG : g 486 = gWith (fun _ => True) 486 := by simp [gWith, g]
  rw [hG]
  apply Higman.gWith_le_sum_of_order_cover splitFamily
  intro G hG _
  obtain ⟨K, hK, φ, hsplit⟩ := twice_odd_split (by decide : ¬ 2 ∣ 243) hG
  let N := FiniteGrp.of K
  have hr := rank_le_five_of_order243 N hK
  by_cases hlo : Group.rank N ≤ 3
  · exact ⟨0, N, hK, hlo, φ, hsplit⟩
  by_cases hmid : Group.rank N = 4
  · exact ⟨1, N, hK, hmid, φ, hsplit⟩
  have hhi : Group.rank N = 5 := by omega
  exact ⟨2, N, hK, hhi, φ, hsplit⟩

private theorem rank_bin_action_count (i : Fin 3) :
    gWith (splitFamily i) 486 ≤ gWith (rankBin i) 243 * actionCap i := by
  apply gWith_by_restricted_kernel_le
  · rintro N N' E e ⟨φ, ⟨u⟩⟩
    exact ⟨_, ⟨u.trans (SemidirectProduct.congr' e.symm (MulEquiv.refl BinaryTwo))⟩⟩
  · intro N hN hr
    apply order486_split_fixed_kernel_le N hN
    intro S
    fin_cases i
    · exact ternary_sylow_two_squares_le_twelve hr S
    · change Group.rank N = 4 at hr
      exact card_sylow_two_ternary_sq_eq_one_le_of_dim_le_four hr.le S
    · change Group.rank N = 5 at hr
      exact card_sylow_two_ternary_sq_eq_one_le_of_dim_le_five hr.le S

private theorem rank_bin_kernel_count (i : Fin 3) : gWith (rankBin i) 243 ≤ kernelCap i := by
  fin_cases i
  · exact (Set.ncard_le_ncard (Set.image_mono (fun _ h => h.1)) (classes_finite 243)).trans
      g_order243_le_10020
  · exact rank_four_order243_le
  · exact rank_five_order243_le

/-- Weighting the kernel classes by rank gives a cap of 237032 at order 486. -/
theorem g_four_hundred_eighty_six_le_237032 : g 486 ≤ 237032 := by
  calc
    _ ≤ ∑ i : Fin 3, gWith (splitFamily i) 486 := cover_rank_bins
    _ ≤ ∑ i : Fin 3, kernelCap i * actionCap i := sum_le_sum fun i _ =>
      (rank_bin_action_count i).trans (Nat.mul_le_mul_right _ (rank_bin_kernel_count i))
    _ = 237032 := by decide

end Erdos1160

/--
info: 'Erdos1160.g_four_hundred_eighty_six_le_237032' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_four_hundred_eighty_six_le_237032
