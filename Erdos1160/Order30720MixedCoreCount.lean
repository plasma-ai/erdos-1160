module

public import Erdos1160.Order30720CoreReduction
public import Erdos1160.Order30720SemidirectCoreCount

import Erdos1160.FifteenCoreFreeQuotientCount
import Erdos1160.Order2304CoreCount
import Erdos1160.Order1024ClassBound
import all Erdos1160.Order3072DihedralLangCount
import Erdos1160.Order512RankFourCount
import Erdos1160.OrderFiveHundredTwelveRankTwo
import all Erdos1160.Order3072RankFiveDihedral
import all Erdos1160.GroupExtensionQuotientCount
import all Erdos1160.Order1920CoreQuotientCount
import Erdos1160.Order256RankBudget
import all Erdos1160.Order3584Count
import Erdos1160.Order3840CoreReduction
import Erdos1160.RestrictedKernelCount

/-!
# The three mixed binary core counts at order 30720

A core-free solvable quotient bounds the number of complement generators.
Each triangular relator takes its value in the Hall fixed subgroup.
-/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160

private def CoreFreeSolvable (Q : FiniteGrp.{0}) : Prop :=
  Group.IsSolvable Q ∧ ∀ K : Subgroup Q, K.Normal → IsPGroup 2 K → K = ⊥

private def CoreQuotientExtension (b : ℕ) (N E : FiniteGrp.{0}) : Prop :=
  ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ b * 15 ∧ CoreFreeSolvable Q ∧ Order1920CoreExtension N Q E

private theorem fixed_fifteen_quotient_le (N Q : FiniteGrp.{0}) {a b D C : ℕ}
    (ha : 7 ≤ a) (ha' : a ≤ 15)
    (hb₁ : 1 ≤ b) (hb₃ : b ≤ 3) (hN : Nat.card N = 2 ^ (a - b))
    (hQ : Nat.card Q = 2 ^ b * 15) (hfree : CoreFreeSolvable Q)
    (hR : ∀ U : Subgroup (MulAut N), Nat.card U = 15 → Nat.card (normalizerSylowTwo U) ≤ D)
    (hfixed : 2 ^ (a - b) ≤ 16 * C) :
    gWith (Order1920CoreExtension N Q) (2 ^ a * 15) ≤
      OddFifteen.actionBound (a - b) * D ^ min b 2 * C ^ (b + 1).choose 2 := by
  let : Group.IsSolvable Q := hfree.1
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨H, hHn, hH, _, _⟩ :=
    exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen (Or.inr rfl) hQ hfree.2
  let : H.Normal := hHn
  let T : Sylow 2 Q := default
  have hT := (sylow_card_index_of_card_eq_prime_pow_mul T hQ (by decide : ¬ 2 ∣ 15)).1
  have hcop : (2 ^ b).Coprime 15 := (by decide : Nat.Coprime 2 15).pow_left b
  have hcomp : (T : Subgroup Q).IsComplement' H :=
    Subgroup.isComplement'_of_coprime (by rw [hT, hH, hQ]) (by rw [hT, hH]; exact hcop)
  let φ : T →* MulAut H :=
    H.normalizerMonoidHom.comp (Subgroup.inclusion (H.normalizer_eq_top ▸ le_top))
  let e : Q ≃* H ⋊[φ] T := (SemidirectProduct.mulEquivSubgroup hcomp.symm).symm
  have hsize : Nat.card N * Nat.card (H ⋊[φ] T) = (2 ^ a * 15) := by
    rw [Nat.card_congr e.symm.toEquiv, hN, hQ, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (show b ≤ a by omega)]
  obtain ⟨z, hz⟩ := order3840_core_quotient_generators Q b hQ hfree.1 hfree.2 T
  have h := OddFifteen.semidirect_core_le N H T (Fin (min b 2)) φ z hz hN
    (by omega) (by omega) hH T.isPGroup' hT hsize hR hfixed
  rw [Nat.card_fin] at h
  have hcover := Higman.gWith_le_of_order_cover (P := Order1920CoreExtension N Q)
    (Q := fun E => ¬ HasNormalPrime 3 E ∧ ¬ HasNormalPrime 5 E ∧
      Nonempty (GroupExtension N E (H ⋊[φ] T))) (n := (2 ^ a * 15)) (by
        rintro E _ ⟨hthree, hfive, _, ⟨S⟩⟩
        exact ⟨hthree, hfive, ⟨changeQuotient e S⟩⟩)
  exact hcover.trans h

private theorem fifteen_core_count_le (R : FiniteGrp.{0} → Prop)
    {a b D C q : ℕ} (ha : 7 ≤ a) (ha' : a ≤ 15)
    (hb₁ : 1 ≤ b) (hb₃ : b ≤ 3) (hQcount : gWith CoreFreeSolvable (2^b*15) ≤ q)
    (hfixed : 2 ^ (a - b) ≤ 16 * C)
    (hnormalizer : ∀ N : FiniteGrp.{0}, Nat.card N = 2 ^ (a - b) → R N →
      ∀ U : Subgroup (MulAut N), Nat.card U = 15 → Nat.card (normalizerSylowTwo U) ≤ D) :
    gWith (fun E => ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ (a - b) ∧ R N ∧
      CoreQuotientExtension b N E) (2 ^ a * 15) ≤ gWith R (2 ^ (a - b)) *
      (q * (OddFifteen.actionBound (a - b) * D ^ min b 2 * C ^ (b + 1).choose 2)) := by
  apply gWith_by_restricted_kernel_le R (CoreQuotientExtension b)
  · rintro N N' E e ⟨Q, hQ, hfree, hthree, hfive, hH, ⟨S⟩⟩
    exact ⟨Q, hQ, hfree, hthree, hfive, hH, ⟨changeKernel e S⟩⟩
  · intro N hN hR
    have h := gWith_by_restricted_kernel_le CoreFreeSolvable (Order1920CoreExtension N)
      (2 ^ b * 15) (2 ^ a * 15) _ (order1920_core_quotient_transport N)
      (fun Q hQ hfree => fixed_fifteen_quotient_le N Q ha ha' hb₁ hb₃ hN hQ hfree
        (hnormalizer N hN hR) hfixed)
    exact h.trans (Nat.mul_le_mul_right _ hQcount)

private def kernelCap512 (r : Fin 10) : ℕ :=
  ![2^48, 2^48, 15120465920, 114894569472, 8429074644992,
    3605191301359, 765880465166, 34899688943, 1127782, 5122] r

private theorem rank_classes_512 (r : Fin 10) :
    gWith (fun N => Group.rank N = r.val) 512 ≤ kernelCap512 r := by
  have hall (d : ℕ) : gWith (fun N => Group.rank N = d) 512 ≤ 2^48 :=
    (Set.ncard_le_ncard (Set.image_mono (fun _ h => h.1)) (classes_finite _)).trans order512_le_two_pow48
  fin_cases r
  · exact hall 0
  · exact hall 1
  · exact order512_rank_two_classes_le
  · exact order512_rank_three_le
  · exact order512_rank_four_le
  · exact order512_rank_five_classes_le
  · exact order512_rank_six_classes_le
  · exact order512_rank_seven_classes_le
  · exact (order512_high_rank_classes_le (r := 8) (by decide) (by decide)).trans_eq (by decide +kernel)
  · exact (order512_high_rank_classes_le (r := 9) (by decide) (by decide)).trans_eq (by decide +kernel)

private def normalizerBound512 (r : ℕ) : ℕ := 2 ^ (r*(r-1)/2 + r*(9-r))

private def kernelWeight512 (r : Fin 10) : ℕ :=
  3 * (6075 * (normalizerBound512 r.val)^2 * 32^3)

theorem gWith_order30720_mixed_core_two_le :
    gWith (Order30720MixedCore 2) 30720 ≤ 60862773385525463951557733737114160332800 := by
  let F (r : Fin 10) (E : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 512 ∧
    Group.rank N = r.val ∧ CoreQuotientExtension 2 N E
  have hcover := Higman.gWith_le_sum_of_order_cover (n := 30720) (P := Order30720MixedCore 2) F (by
    rintro E _ ⟨N,hN,h⟩
    have hr := rank_le_of_card_two_pow N (a := 9) hN
    exact ⟨⟨Group.rank N,by omega⟩,N,hN,rfl,h⟩)
  have hrow (r : Fin 10) : gWith (F r) 30720 ≤ kernelCap512 r * kernelWeight512 r := by
    have h := fifteen_core_count_le (fun N => Group.rank N = r.val) (b := 2)
      (a := 11) (by decide) (by decide) (D := normalizerBound512 r.val) (C := 32)
      (by decide) (by decide) FifteenCoreFree.quotient_count_two (by decide) (fun N hN hr U _ => by
        exact (card_normalizerSylowTwo_binary_le_of_rank (n := 9) hN U).trans_eq
          (by rw [hr]; rfl))
    exact h.trans (Nat.mul_le_mul_right _ (rank_classes_512 r))
  exact hcover.trans ((Finset.sum_le_sum (fun r _ => hrow r)).trans_eq (by decide +kernel))

theorem gWith_order30720_mixed_core_one_le :
    gWith (Order30720MixedCore 1) 30720 ≤ 141944415370195850294952443400054374400 := by
  have h := fifteen_core_count_le (fun _ => True) (b := 1)
    (a := 11) (by decide) (by decide) (D := 2 ^ 45) (C := 64) (by decide) (by decide)
    FifteenCoreFree.quotient_count_one
    (by decide) (fun N hN _ U _ => card_normalizerSylowTwo_le_choose_two_of_binary_order hN U)
  have hw : 3 * (OddFifteen.actionBound (11 - 1) * (2 ^ 45) ^ min 1 2 *
      64 ^ ((1 : ℕ) + 1).choose 2) = 123117154813240934400 := by decide +kernel
  have hcount : gWith (Order30720MixedCore 1) 30720 ≤ g 1024 * 123117154813240934400 := by
    simpa only [Order30720MixedCore, OddFifteen.mixedCore, CoreQuotientExtension,
      CoreFreeSolvable, gWith, g, true_and, and_true, hw,
      show (2 : ℕ) ^ 11 * 15 = 30720 by decide,
      show (2 : ℕ)^(11-1) = 1024 by decide]
      using h
  exact hcount.trans ((Nat.mul_le_mul_right _ order1024_classes_le_two_pow60).trans_eq (by decide +kernel))

theorem gWith_order30720_mixed_core_three_le :
    gWith (Order30720MixedCore 3) 30720 ≤ 14440957138619142406485446651962982400 := by
  have h := fifteen_core_count_le (fun _ => True) (b := 3)
    (a := 11) (by decide) (by decide) (D := 2 ^ 28) (C := 16) (by decide) (by decide)
    FifteenCoreFree.quotient_count_three
    (by decide) (fun N hN _ U _ => card_normalizerSylowTwo_le_choose_two_of_binary_order hN U)
  have hw : 1 * (OddFifteen.actionBound (11 - 3) * (2 ^ 28) ^ min 3 2 *
      16 ^ ((3 : ℕ) + 1).choose 2) = 7344224354158872236340019200 := by decide +kernel
  have hcount : gWith (Order30720MixedCore 3) 30720 ≤ g 256 * 7344224354158872236340019200 := by
    simpa only [Order30720MixedCore, OddFifteen.mixedCore, CoreQuotientExtension,
      CoreFreeSolvable, gWith, g, true_and, and_true, hw,
      show (2 : ℕ) ^ 11 * 15 = 30720 by decide,
      show (2 : ℕ)^(11-3) = 256 by decide]
      using h
  exact hcount.trans ((Nat.mul_le_mul_right _ order256_count_le_1966301197).trans_eq (by decide +kernel))

end Erdos1160
