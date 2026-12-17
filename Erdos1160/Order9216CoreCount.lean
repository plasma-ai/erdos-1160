module

public import Erdos1160.Order1024ClassBound
import Erdos1160.JointFiniteSeedAfterAbelianRankFiveKernels
import all Erdos1160.Order3072DihedralLangCount
import all Erdos1160.Order2304NormalSubgroups
public import Erdos1160.Order2304FaithfulNineCount
public import Erdos1160.Order1152SemidirectCoreCount
import Erdos1160.SolvableOddCoreGenerators
import Erdos1160.Order1536Count
import Erdos1160.OrderOneHundredTwentyEightCount
import Erdos1160.OrderOneHundredTwentyEightRankFiveSharedSpectral
import Erdos1160.OrderOneHundredFortyFourSharp
import Erdos1160.OrderNinetySixNormalThree
import Erdos1160.OrderOneHundredTwentyEightVerifiedCertificates
import Erdos1160.OrderOneHundredTwentyEightHighRank
import Erdos1160.OrderSeventyTwo
import Erdos1160.Order36CoreFreeCount
import Erdos1160.OrderThirtySix
import Erdos1160.OrderTwicePrimeSquare
import Erdos1160.OrderSixtyFourCount
import Erdos1160.OrderSixtyFourHighRank
import Erdos1160.OrderSixtyFourRankFiveCount
import Erdos1160.HigmanThirdLayerRankOneUnion
import all Erdos1160.Order1152SylowCore
import all Erdos1160.Order1152CoreQuotientCount
import all Erdos1160.Order768NormalSylowBudget
import all Erdos1160.Order3584Count

/-!
# Counting groups of order 9216

The Sylow two core leaves a quotient of order 18, 36, 72 or 144.
In each quotient the binary complement needs at most two generators.
-/

public section

open CategoryTheory Finset Subgroup

namespace Erdos1160

/-- An order-nine complement has at most two generators. Its normalized images lie in a fixed Sylow three subgroup. -/
theorem normal_sylow_two_odd_nine_le_ten (a : ℕ) (ha : a ≤ 10) :
    gWith HasNormalSylowTwo (2 ^ a * 9) ≤ g (2 ^ a) * (2 * 729 ^ 2) := by
  let R (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = (2 ^ a) ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 9 ∧ True ∧ HasSplitPresentation N Q E
  have hcover : classesWith HasNormalSylowTwo (2 ^ a * 9) ⊆ classesWith R (2 ^ a * 9) := by
    rintro _ ⟨G, ⟨hG, h⟩, rfl⟩
    obtain ⟨N, hN, Q, hQ, hsplit⟩ := exists_odd_nine_split_of_normal_two a G hG h
    exact ⟨G, ⟨hG, N, hN, Q, hQ, trivial, hsplit⟩, rfl⟩
  have hB (N Q : FiniteGrp.{0}) (hN : Nat.card N = (2 ^ a)) (hQ : Nat.card Q = 9) :
      gWith (HasSplitPresentation N Q) (2 ^ a * 9) ≤ 729 ^ 2 := by
    let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let : Finite (MulAut N) := Finite.of_injective
      (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    let S : Sylow 3 (MulAut N) := default
    have hR : Group.rank N ≤ 10 := (rank_le_of_card_two_pow N (a := a) hN).trans ha
    have hpart (r : Fin 11) : 3 ^ (r.val / 2 + (r.val / 2).factorial.factorization 3) ≤ 729 := by
      revert r
      decide +kernel
    have hS : Nat.card S ≤ 729 :=
      (Nat.le_of_dvd (by positivity) (card_sylow_three_mulAut_dvd_three_pow_frattini
        (IsPGroup.of_card (n := a) hN) S)).trans (hpart ⟨Group.rank N, Nat.lt_succ_of_le hR⟩)
    exact gWith_split_le_of_sylow_aut N Q (2 ^ a * 9) 729 2 (IsPGroup.of_card (n := 2) hQ)
      (rank_le_two_of_card_prime_sq Nat.prime_three hQ) S hS (by decide)
  have hR := gWith_split_le_of_kernel_and_complement_bounds
    (2 ^ a) 9 (2 ^ a * 9) (729 ^ 2) (fun _ => True) (fun _ _ _ _ => trivial) (fun N Q hN hQ _ => hB N Q hN hQ)
  calc
    _ ≤ gWith R (2 ^ a * 9) := Set.ncard_le_ncard hcover (classesWith_finite _ _)
    _ ≤ g (2 ^ a) * (g 9 * 729 ^ 2) := hR
    _ ≤ g (2 ^ a) * (2 * 729 ^ 2) := by rw [g_nine]

private def CoreFreeSolvable (Q : FiniteGrp.{0}) : Prop :=
  Group.IsSolvable Q ∧ ∀ K : Subgroup Q, K.Normal → IsPGroup 2 K → K = ⊥

private def CoreQuotientExtension (b : ℕ) (N E : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ b * 9 ∧ CoreFreeSolvable Q ∧ Order1152CoreExtension N Q E

/-- Every group of order 9216 has one of the stated normal subgroups or
a mixed Sylow two core of order 64, 128, 256 or 512. -/
private theorem order9216_normal_cases (G : FiniteGrp.{0}) (hG : Nat.card G = 9216) :
    HasNormalSylowTwo G ∨ HasNormalPrime 3 G ∨
      (∃ L : Subgroup G, L.Normal ∧ Nat.card L = 9) ∨
      ∃ b, (1 ≤ b ∧ b ≤ 4) ∧ ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ (10 - b) ∧
        4 ≤ Group.rank N ∧ CoreQuotientExtension b N G := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Group.IsSolvable G := isSolvable_of_card_two_pow_mul_nine (a := 10) hG
  let P : Sylow 2 G := default
  let K := P.normalCore
  by_cases hnormal : HasNormalSylowTwo G
  · exact Or.inl hnormal
  by_cases hthree : HasNormalPrime 3 G
  · exact Or.inr (Or.inl hthree)
  by_cases hnine : ∃ L : Subgroup G, L.Normal ∧ Nat.card L = 9
  · exact Or.inr (Or.inr (Or.inl hnine))
  obtain ⟨b, hb10, hQ, hb4⟩ := exists_card_solvable_sylowCore_quotient_odd_nine_or_fifteen P
    (a := 10) (Or.inl rfl) hG
  have hKcard : Nat.card K = 2 ^ (10 - b) := by
    have hM := K.card_mul_index
    rw [K.index_eq_card, hQ, hG] at hM
    have hpow : 2 ^ (10 - b) * (2 ^ b * 9) = 9216 := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hb10]
      decide
    exact Nat.eq_of_mul_eq_mul_right (by positivity) (hM.trans hpow.symm)
  have hb1 : 1 ≤ b := by
    by_contra! hb
    have hb0 : b = 0 := by omega
    have hPcard := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 10) hG
      (show ¬ 2 ∣ 9 by decide)).1
    have hKP : K = P.toSubgroup := Subgroup.eq_of_le_of_card_ge P.normalCore_le (by
      rw [hPcard, hKcard, hb0, Nat.sub_zero])
    exact hnormal ⟨P, hKP ▸ inferInstanceAs K.Normal⟩
  have hcore (N : Subgroup (G ⧸ K)) (hn : N.Normal) (hp : IsPGroup 2 N) : N = ⊥ := by
    let : N.Normal := hn
    exact normal_pgroup_eq_bot_sylowCore_quotient P N hp
  obtain ⟨H, hHn, hH, _, _⟩ :=
    exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen
      (a := b) (q := 9) (Or.inl rfl) hQ hcore
  let : H.Normal := hHn
  have hKpow : IsPGroup 2 K := IsPGroup.of_card hKcard
  have hA : 9 ∣ Nat.card (MulAut K) := by
    by_contra h
    obtain ⟨L, hLnormal, hL⟩ :=
      exists_normal_three_or_nine_over_normal_two K hKpow h H hH
    rcases hL with hL | hL
    · exact hthree ⟨L, hLnormal, hL⟩
    · exact hnine ⟨L, hLnormal, hL⟩
  have hr := rank_four_le_of_nine_dvd_mulAut hKpow hA
  have hcases : 1 ≤ b ∧ b ≤ 4 := ⟨hb1, hb4⟩
  have hsol : Group.IsSolvable (G ⧸ K) := (isSolvable_iff_sylow_core_quotient P).mp inferInstance
  exact Or.inr (Or.inr (Or.inr ⟨b, hcases, FiniteGrp.of K, hKcard, hr,
    FiniteGrp.of (G ⧸ K), hQ, ⟨hsol, hcore⟩, hthree, hnine, ⟨H, hHn, hH⟩,
    ⟨extensionOfQuotient K (MulEquiv.refl _)⟩⟩))

private theorem order9216_fixed_core_quotient_le (N Q : FiniteGrp.{0}) {b B D C : ℕ}
    (hb₁ : 1 ≤ b) (hb₃ : b ≤ 4) (hN : Nat.card N = 2 ^ (10 - b))
    (hQ : Nat.card Q = 2 ^ b * 9) (hfree : CoreFreeSolvable Q)
    (hS : ∀ S : Sylow 3 (MulAut N), Nat.card S ≤ B)
    (hR : ∀ U : Subgroup (MulAut N), Nat.card U = 9 → Nat.card (normalizerSylowTwo U) ≤ D)
    (hfixed : 2 ^ (10 - b) ≤ 16 * C) :
    gWith (Order1152CoreExtension N Q) 9216 ≤
      B ^ 2 * D ^ min b 2 * C ^ ((2 ^ b - 1) * min b 2) := by
  let : Group.IsSolvable Q := hfree.1
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨H, hHn, hH, _, _⟩ :=
    exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen (Or.inl rfl) hQ hfree.2
  let : H.Normal := hHn
  let T : Sylow 2 Q := default
  have hT := (sylow_card_index_of_card_eq_prime_pow_mul T hQ (by decide : ¬ 2 ∣ 9)).1
  have hcop : (2 ^ b).Coprime 9 := (by decide : Nat.Coprime 2 9).pow_left b
  have hcomp : (T : Subgroup Q).IsComplement' H :=
    Subgroup.isComplement'_of_coprime (by rw [hT, hH, hQ]) (by rw [hT, hH]; exact hcop)
  let φ : T →* MulAut H :=
    H.normalizerMonoidHom.comp (Subgroup.inclusion (H.normalizer_eq_top ▸ le_top))
  let e : Q ≃* H ⋊[φ] T := (SemidirectProduct.mulEquivSubgroup hcomp.symm).symm
  have hsize : Nat.card N * Nat.card (H ⋊[φ] T) = 9216 := by
    rw [Nat.card_congr e.symm.toEquiv, hN, hQ, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (show b ≤ 10 by omega)]
    decide
  obtain ⟨z, hz⟩ := exists_generators_sylow_two_of_solvable_odd_nine_or_fifteen T (Or.inl rfl) hQ hfree.2
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := hall_nine_semidirect_core_le_without_identity_row N H T (Fin (min b 2)) φ z hz
    hN hH T.isPGroup' (a := 10) hsize hS hR hfixed
  rw [hT, Nat.card_fin] at h
  have hcover := Higman.gWith_le_of_order_cover (P := Order1152CoreExtension N Q)
    (Q := fun E => ¬ HasNormalPrime 3 E ∧ (¬ ∃ L : Subgroup E, L.Normal ∧ Nat.card L = 9) ∧
      Nonempty (GroupExtension N E (H ⋊[φ] T))) (n := 9216) (by
        rintro E _ ⟨hthree, hfive, _, ⟨S⟩⟩
        exact ⟨hthree, hfive, ⟨changeQuotient e S⟩⟩)
  exact hcover.trans h

private theorem order9216_core_count_of_kernel_restriction (R : FiniteGrp.{0} → Prop)
    {b B D C : ℕ} (hb₁ : 1 ≤ b) (hb₃ : b ≤ 4) (hfixed : 2 ^ (10 - b) ≤ 16 * C)
    (hsylow : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ (10 - b) → R N →
      ∀ S : Sylow 3 (MulAut N), Nat.card S ≤ B)
    (hnormalizer : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ (10 - b) → R N →
      ∀ U : Subgroup (MulAut N), Nat.card U = 9 → Nat.card (normalizerSylowTwo U) ≤ D) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ (10 - b) ∧ R N ∧
      CoreQuotientExtension b N E) 9216 ≤ gWith R (2 ^ (10 - b)) *
      (gWith CoreFreeSolvable (2 ^ b * 9) * (B ^ 2 * D ^ min b 2 * C ^ ((2 ^ b - 1) * min b 2))) := by
  apply gWith_by_restricted_kernel_le R (CoreQuotientExtension b)
  · rintro N N' E e ⟨Q, hQ, hfree, hthree, hfive, hH, ⟨S⟩⟩
    exact ⟨Q, hQ, hfree, hthree, hfive, hH, ⟨changeKernel e S⟩⟩
  · intro N hN hR
    have h := gWith_by_restricted_kernel_le CoreFreeSolvable (Order1152CoreExtension N)
      (2 ^ b * 9) 9216 _ (order1152_core_quotient_transport N)
      (fun Q hQ hfree => order9216_fixed_core_quotient_le N Q hb₁ hb₃ hN hQ hfree
        (hsylow N hN hR) (hnormalizer N hN hR) hfixed)
    exact h

private def order9216KernelCap : Fin 4 → Fin 6 → ℕ :=
  ![![281474976710656, 281474976710656, 765880465166, 34899688943, 1127782, 5122],
    ![433061888, 1497739389, 19340686, 512, 1, 0],
    ![68096, 26739, 256, 1, 0, 0],
    ![1068, 7, 1, 0, 0, 0]]

private def order9216QuotientCap : Fin 4 → ℕ := ![5, 5, 291, 3112]

private def order9216Weight (i : Fin 4) (r : ℕ) : ℕ :=
  let b := i.val + 1
  let n := 10 - b
  let B := 3 ^ (r / 2 + (r / 2).factorial.factorization 3)
  let D := 2 ^ (r * (r - 1) / 2 + r * (n - r))
  let C := 2 ^ (n - 4)
  order9216QuotientCap i * (B ^ 2 * D ^ min b 2 * C ^ ((2 ^ b - 1) * min b 2))

private theorem quotient_cap (i : Fin 4) :
    gWith CoreFreeSolvable (2 ^ (i.val + 1) * 9) ≤ order9216QuotientCap i := by
  have h (n : ℕ) : gWith CoreFreeSolvable n ≤ g n :=
    Set.ncard_le_ncard (Set.image_mono fun _ hn => hn.1) (classes_finite _)
  fin_cases i
  · exact (h 18).trans g_eighteen_le_five
  · exact gWith_order36_core_free_le_five
  · exact (h 72).trans g_seventy_two_le_two_hundred_ninety_one
  · exact (h 144).trans g_one_hundred_forty_four_le_3112

private theorem kernel_cap (i : Fin 4) (j : Fin 6) (hr : 4 + j.val ≤ 10 - (i.val + 1)) :
    gWith (fun N => Group.rank N = 4 + j.val) (2 ^ (10 - (i.val + 1))) ≤ order9216KernelCap i j := by
  fin_cases i <;> fin_cases j <;> norm_num at hr
  · exact (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite _)).trans order512_le_two_pow48
  · exact (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite _)).trans order512_le_two_pow48
  · exact order512_rank_six_classes_le
  · exact order512_rank_seven_classes_le
  · exact (order512_high_rank_classes_le (r := 8) (by decide) (by decide)).trans_eq (by decide +kernel)
  · exact (order512_high_rank_classes_le (r := 9) (by decide) (by decide)).trans_eq (by decide +kernel)
  · exact order256_rank_le_cap 4
  · exact order256_rank_le_cap 5
  · exact order256_rank_le_cap 6
  · exact order256_rank_le_cap 7
  · exact order256_rank_le_cap 8
  · exact g_one_hundred_twenty_eight_middle_rank_caps.2.2
  · exact g_one_hundred_twenty_eight_rank_five_le_26739
  · exact g_one_hundred_twenty_eight_rank_six_le
  · exact g_one_hundred_twenty_eight_rank_seven_le_one
  · exact (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite _)).trans g_sixty_four_le_1068
  · exact g_sixty_four_rank_five_le_seven
  · exact g_sixty_four_rank_six_le_one

private def coreAt (i : Fin 4) (j : Fin 6) (G : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ (10 - (i.val + 1)) ∧ Group.rank N = 4 + j.val ∧
    CoreQuotientExtension (i.val + 1) N G

private theorem core_at_le (i : Fin 4) (j : Fin 6) :
    gWith (coreAt i j) 9216 ≤ order9216KernelCap i j * order9216Weight i (4 + j.val) := by
  let b := i.val + 1
  let n := 10 - b
  let r := 4 + j.val
  by_cases hr : r ≤ n
  · have h := order9216_core_count_of_kernel_restriction (fun N => Group.rank N = r)
      (b := b) (B := 3 ^ (r / 2 + (r / 2).factorial.factorization 3))
      (D := 2 ^ (r * (r - 1) / 2 + r * (n - r))) (C := 2 ^ (n - 4))
      (by dsimp [b]; omega) (by dsimp [b]; omega) (by fin_cases i <;> decide)
      (fun N hN hR S => by
        rw [← hR]
        exact Nat.le_of_dvd (by positivity) (card_sylow_three_mulAut_dvd_three_pow_frattini
          (IsPGroup.of_card hN) S))
      (fun N hN hR U _ => hR ▸ card_normalizerSylowTwo_binary_le_of_rank hN U)
    exact h.trans (Nat.mul_le_mul (kernel_cap i j hr) (Nat.mul_le_mul_right _ (quotient_cap i)))
  · have he : classesWith (coreAt i j) 9216 = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro _ ⟨E, ⟨_, N, hN, hR, _⟩, rfl⟩
      have hu := rank_le_of_card_two_pow N hN
      rw [hR] at hu
      exact hr hu
    change (classesWith (coreAt i j) 9216).ncard ≤ _
    rw [he, Set.ncard_empty]
    exact Nat.zero_le _

private def mixedCore (E : FiniteGrp.{0}) : Prop :=
  ∃ b, (1 ≤ b ∧ b ≤ 4) ∧ ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ (10 - b) ∧
    4 ≤ Group.rank N ∧ CoreQuotientExtension b N E

private theorem order9216_mixed_core_le :
    gWith mixedCore 9216 ≤ 327089376366691395042804870835863552 := by
  let F (k : Fin 4 × Fin 6) := coreAt k.1 k.2
  calc
    _ ≤ ∑ k, gWith (F k) 9216 := by
      apply Higman.gWith_le_sum_of_order_cover F
      rintro E _ ⟨b, ⟨hb, hb'⟩, N, hN, hR, hcore⟩
      have hr := rank_le_of_card_two_pow N hN
      let i : Fin 4 := ⟨b - 1, by omega⟩
      let j : Fin 6 := ⟨Group.rank N - 4, by omega⟩
      refine ⟨(i, j), N, ?_, ?_, ?_⟩
      · simpa only [show i.val + 1 = b by dsimp [i]; omega] using hN
      · dsimp [j]
        omega
      · simpa only [show i.val + 1 = b by dsimp [i]; omega] using hcore
    _ ≤ ∑ k : Fin 4 × Fin 6, order9216KernelCap k.1 k.2 * order9216Weight k.1 (4 + k.2.val) :=
      sum_le_sum fun k _ => core_at_le k.1 k.2
    _ = _ := by decide +kernel

/-- The three normal families and the four mixed core sizes cover every order-9216 group. -/
theorem order9216_count_le : g 9216 ≤ 327090644018971570560842105618432000 := by
  let F : Fin 4 → FiniteGrp.{0} → Prop := ![HasNormalSylowTwo, HasNormalThree,
    fun G => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9, mixedCore]
  have h := Higman.gWith_le_sum_of_order_cover F (n := 9216) (P := fun _ => True) (by
    intro E hE _
    rcases order9216_normal_cases E hE with h | h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
    · exact ⟨3, h⟩)
  have htwo : gWith (F 0) 9216 ≤ 2 ^ 60 * (2 * 729 ^ 2) :=
    (normal_sylow_two_odd_nine_le_ten 10 (by decide)).trans
      (Nat.mul_le_mul_right _ order1024_classes_le_two_pow60)
  have hthree : gWith (F 1) 9216 ≤ 2 ^ 67 * 3072 :=
    (normal_three_odd_nine_le 1024 (by decide)).trans (Nat.mul_le_mul_right _ order3072_le_two_pow67)
  have hnine : gWith (F 2) 9216 ≤ 2 ^ 60 * 1024 + 2 ^ 60 * 16 ^ 10 := by
    have h9 := normal_nine_binary_complement_le 10
    rw [show (2 : ℕ) ^ 10 = 1024 by decide, show 1024 * 9 = 9216 by decide] at h9
    exact h9.trans (Nat.add_le_add (Nat.mul_le_mul_right _ order1024_classes_le_two_pow60)
      (Nat.mul_le_mul_right _ order1024_classes_le_two_pow60))
  have hm : gWith (F 3) 9216 ≤ 327089376366691395042804870835863552 := order9216_mixed_core_le
  have hsum : g 9216 ≤ gWith (F 0) 9216 + (gWith (F 1) 9216 +
      (gWith (F 2) 9216 + gWith (F 3) 9216)) := by
    have h0 : gWith (fun _ => True) 9216 = g 9216 := by simp [gWith, g]
    rw [h0] at h
    simpa only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = (3 : Fin 4) by decide] using h
  exact hsum.trans ((Nat.add_le_add htwo (Nat.add_le_add hthree (Nat.add_le_add hnine hm))).trans
    (by decide))

/-- The order-9216 solvable row of the exponent-fourteen subtotal. -/
theorem order9216_solvable_count_le :
    gWith (fun G => Group.IsSolvable G) 9216 ≤ 327090644018971570560842105618432000 :=
  (Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite 9216)).trans order9216_count_le

end Erdos1160

/--
info: 'Erdos1160.order9216_solvable_count_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order9216_solvable_count_le
