module

public import Erdos1160.CumulativeThirteenStructuralResidual
public import Erdos1160.SmallSylowTransferSolvability
import Mathlib.Data.Finset.NatDivisors
import Erdos1160.SimpleAbelianSylowTransfer
import Erdos1160.OrderThreeHundredEightySylow
import Erdos1160.OrderSevenHundredSixtySylow
import all Erdos1160.Order1260SimpleDivisors

public section

open Finset Subgroup

namespace Erdos1160.SeedThirteen

theorem sylowNecessary_of_simple (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hns : ¬ Group.IsSolvable G) : sylowNecessary (Nat.card G) := by
  refine ⟨lt_of_not_ge (fun h => hns (isSolvable_of_primeFactors_card_le_two G h)), ?_, ?_⟩
  · intro a ha hm
    exact hns (isSolvable_of_dvd_cumulativeTwelveSimpleDivisorOrder ha G hm)
  · intro p hp
    obtain ⟨r, hr, hmod, hgt, hfac, hprime⟩ := exists_simple_sylow_count hns rfl hp
    exact ⟨r, hr, hgt, hmod, Or.inr hfac, hprime⟩

/-- A Sylow subgroup of prime-square order in a nonsolvable simple group has
a nontrivial normalizer action. Its image divides both the relative index
of the Sylow subgroup and the order of the general linear group of the plane. -/
theorem exists_square_sylow_nontrivial_action (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hns : ¬ Group.IsSolvable G) {p : ℕ} (hp : p ∈ (Nat.card G).primeFactors)
    (he : (Nat.card G).factorization p = 2) :
    let m := Nat.card G / p ^ 2
    ∃ d ∈ m.divisors, 1 < d ∧ d ≡ 1 [MOD p] ∧
      ¬ (m / d).Coprime ((p ^ 2 - 1) * (p ^ 2 - p)) := by
  let : Fact p.Prime := ⟨Nat.prime_of_mem_primeFactors hp⟩
  let P : Sylow p G := default
  let m := Nat.card G / p ^ 2
  let d := Nat.card (Sylow p G)
  let N := normalizer (P : Set G)
  let C := centralizer (P : Set G)
  have hP : Nat.card P = p ^ 2 := by rw [P.card_eq_multiplicity, he]
  have hi : (P : Subgroup G).index = m := by
    rw [Subgroup.index_eq_card_div, hP]
  have htop : (P : Subgroup G) ≠ ⊤ := sylow_ne_top_of_not_solvable hns P
  have hn : N ≠ ⊤ := by
    intro ht
    let : P.toSubgroup.Normal := normalizer_eq_top_iff.mp ht
    exact ((IsSimpleGroup.eq_bot_or_eq_top_of_normal P.toSubgroup).elim
      (P.ne_bot_of_dvd_card (Nat.dvd_of_mem_primeFactors hp)) htop)
  have hdi : 1 < d := by
    rw [show d = N.index from P.card_eq_index_normalizer]
    exact one_lt_index_of_ne_top hn
  have hdiv : d ∣ m := by
    rw [← hi]
    exact P.card_dvd_index
  have hm : m ≠ 0 := by
    rw [← hi]
    exact P.toSubgroup.index_ne_zero_of_finite
  refine ⟨d, Nat.mem_divisors.mpr ⟨hdiv, hm⟩, hdi, card_sylow_modEq_one p G, ?_⟩
  intro hcop
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq hP
  have hmul : (P : Subgroup G).relIndex N * d = m := by
    rw [show d = N.index from P.card_eq_index_normalizer]
    exact (relIndex_mul_index (show (P : Subgroup G) ≤ N from le_normalizer)).trans hi
  have hau : C.relIndex N ∣ Nat.card (MulAut P) := by
    have h := card_dvd_of_injective _ (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
    rwa [normalizerMonoidHom_ker, ← index, ← relIndex] at h
  have hrel : C.relIndex N ∣ m / d := by
    rw [← hmul, Nat.mul_div_cancel _ (Nat.card_pos : 0 < Nat.card (Sylow p G))]
    exact relIndex_dvd_of_le_left N P.le_centralizer
  have hc : N ≤ C := relIndex_eq_one.mp (Nat.eq_one_of_dvd_coprimes hcop hrel
    (hau.trans (card_mulAut_prime_square_dvd (Fact.out : p.Prime) hP)))
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' (G := P) p
    (hP.symm ▸ dvd_pow_self p (by decide : 2 ≠ 0))
  have hzc : (z : G) ∈ centralizer (N : Set G) := fun x hx =>
    (Subgroup.mem_centralizer_iff.mp (hc hx) z z.property).symm
  have hz1 : z = 1 := Subtype.ext (eq_one_of_centralizes_abelian_sylow_normalizer P htop z.property hzc)
  exact (Fact.out : p.Prime).ne_one (hz.symm.trans (hz1 ▸ orderOf_one))

private def squareObstruction (m : ℕ) : Prop :=
  ∃ p ∈ m.primeFactors, m.factorization p = 2 ∧
    ∀ d ∈ (m / p ^ 2).divisors, 1 < d → d ≡ 1 [MOD p] →
      (m / p ^ 2 / d).Coprime ((p ^ 2 - 1) * (p ^ 2 - p))

private instance (m : ℕ) : Decidable (squareObstruction m) := by
  unfold squareObstruction
  infer_instance

private abbrev transferCertificate (n : ℕ) :=
  ∀ m ∈ n.divisors, ¬ sylowNecessary m ∨ m = 760 ∨ squareObstruction m

private theorem zero_of_transferCertificate {n : ℕ} (hn : 0 < n) (hc : transferCertificate n) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  have hs (G : FiniteGrp.{0}) (hG : Nat.card G = n) : Group.IsSolvable G := by
    refine isSolvable_of_simple_divisor_orders (n := n) ?_ G hG
    intro H hd hs
    let : IsSimpleGroup H := hs
    by_contra hns
    rcases hc _ (Nat.mem_divisors.mpr ⟨hd, hn.ne'⟩) with h | h | ⟨p, hp, he, hcop⟩
    · exact h (sylowNecessary_of_simple H hns)
    · obtain ⟨K, hnK, hK⟩ := order760_has_normal_nineteen order380_has_normal_nineteen h
      let : K.Normal := hnK
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with hb | ht
      · rw [hb, card_bot] at hK
        contradiction
      · rw [ht, card_top, h] at hK
        contradiction
    · obtain ⟨d, hd, hgt, hmod, hn⟩ := exists_square_sylow_nontrivial_action H hns hp he
      exact hn (hcop d hd hgt hmod)
  have he : {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G} = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro G ⟨hG, hns⟩
    exact hns (hs G hG)
  simp [gWith, he]

@[expose] def transferZeroOrders : Finset ℕ :=
  [4900, 4950, 5236, 5320, 5852, 6080, 6760, 6776, 7600, 7875].toFinset

open scoped Pointwise in
private def factoredDivisors (n : ℕ) : Finset ℕ :=
  if n = 0 then ∅ else (n.primeFactorsList.map Nat.divisors).prod

private theorem factoredDivisors_eq (n : ℕ) : factoredDivisors n = n.divisors := by
  by_cases hn : n = 0
  · simp [factoredDivisors, hn]
  · rw [factoredDivisors, ite_eq_right hn, ← List.nat_divisors_prod, Nat.prod_primeFactorsList hn]

private abbrev rowTest (m : ℕ) := ¬ sylowNecessary m ∨ m = 760 ∨ squareObstruction m

private def witnessPrime : ℕ → ℕ
  | 105 | 165 | 525 | 825 | 1575 | 2475 | 2625 | 7875 => 3
  | 315 | 380 | 495 | 665 | 700 => 5
  | 476 | 532 | 1064 | 1309 | 1463 => 7
  | 308 | 616 | 836 | 3388 | 6776 => 11
  | 3380 | 6760 => 13
  | 748 => 17
  | 1520 | 1900 | 2660 | 3040 | 3800 | 5320 | 6080 | 7600 => 19
  | _ => 2

private abbrev ordinaryFailure (m p v : ℕ) :=
  ∀ r ∈ factoredDivisors (m / p ^ v), ¬ (1 < r ∧ r ≡ 1 [MOD p] ∧
    (32 < r ∨ m ∣ r.factorial) ∧ (v = 1 → ¬ (m / r).Coprime (p - 1) ∧
      (r = p + 1 → m / r ∣ p * (p - 1))))

private abbrev squareFailure (m p : ℕ) :=
  ∀ r ∈ factoredDivisors (m / p ^ 2), 1 < r → r ≡ 1 [MOD p] →
    (m / p ^ 2 / r).Coprime ((p ^ 2 - 1) * (p ^ 2 - p))

private abbrev checkedAt (m : ℕ) :=
  let p := witnessPrime m
  let v := m.primeFactorsList.count p
  m = 760 ∨ m.primeFactors.card ≤ 2 ∨ (∃ a ∈ cumulativeTwelveSimpleDivisorOrders, m ∣ a) ∨
    (p ∈ m.primeFactors ∧ (ordinaryFailure m p v ∨ (v = 2 ∧ squareFailure m p)))

private theorem checkedAt_sound (m : ℕ) (hh : checkedAt m) : rowTest m := by
  let p := witnessPrime m
  rcases hh with hh | hh | ⟨a, ha, hh⟩ | ⟨hp, hbad | ⟨hv, hbad⟩⟩
  · exact Or.inr (Or.inl hh)
  · exact Or.inl fun h => (not_lt_of_ge hh) h.1
  · exact Or.inl fun h => h.2.1 a ha hh
  · refine Or.inl fun h => ?_
    obtain ⟨r, hr, hc⟩ := h.2.2 p hp
    apply hbad r (by simpa only [factoredDivisors_eq, Nat.primeFactorsList_count_eq] using hr)
    simpa only [Nat.primeFactorsList_count_eq] using hc
  · refine Or.inr (Or.inr ⟨p, hp, ?_, ?_⟩)
    · simpa only [Nat.primeFactorsList_count_eq] using hv
    · intro d hd hgt hmod
      exact hbad d (by simpa only [factoredDivisors_eq] using hd) hgt hmod

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private def block0 : Finset ℕ := [1, 2, 3, 4, 5, 6, 7, 8].toFinset
private theorem valid0 : ∀ m ∈ block0, checkedAt m := by decide +kernel

private def block1 : Finset ℕ := [9, 10, 11, 13, 14, 15, 16, 17].toFinset
private theorem valid1 : ∀ m ∈ block1, checkedAt m := by decide +kernel

private def block2 : Finset ℕ := [18, 19, 20, 21, 22, 25, 26, 28].toFinset
private theorem valid2 : ∀ m ∈ block2, checkedAt m := by decide +kernel

private def block3 : Finset ℕ := [30, 32, 33, 34, 35, 38, 40, 44].toFinset
private theorem valid3 : ∀ m ∈ block3, checkedAt m := by decide +kernel

private def block4 : Finset ℕ := [45, 49, 50, 52, 55, 56, 63, 64].toFinset
private theorem valid4 : ∀ m ∈ block4, checkedAt m := by decide +kernel

private def block5 : Finset ℕ := [65, 66, 68, 70, 75, 76, 77, 80].toFinset
private theorem valid5 : ∀ m ∈ block5, checkedAt m := by decide +kernel

private def block6 : Finset ℕ := [88, 90, 95, 98, 99, 100, 104, 105].toFinset
private theorem valid6 : ∀ m ∈ block6, checkedAt m := by decide +kernel

private def block7 : Finset ℕ := [110, 119, 121, 125, 130, 133, 140, 150].toFinset
private theorem valid7 : ∀ m ∈ block7, checkedAt m := by decide +kernel

private def block8 : Finset ℕ := [152, 154, 160, 165, 169, 175, 187, 190].toFinset
private theorem valid8 : ∀ m ∈ block8, checkedAt m := by decide +kernel

private def block9 : Finset ℕ := [196, 198, 200, 209, 225, 238, 242, 245].toFinset
private theorem valid9 : ∀ m ∈ block9, checkedAt m := by decide +kernel

private def block10 : Finset ℕ := [260, 266, 275, 280, 304, 308, 315, 320].toFinset
private theorem valid10 : ∀ m ∈ block10, checkedAt m := by decide +kernel

private def block11 : Finset ℕ := [330, 338, 350, 374, 375, 380, 400, 418].toFinset
private theorem valid11 : ∀ m ∈ block11, checkedAt m := by decide +kernel

private def block12 : Finset ℕ := [450, 475, 476, 484, 490, 495, 520, 525].toFinset
private theorem valid12 : ∀ m ∈ block12, checkedAt m := by decide +kernel

private def block13 : Finset ℕ := [532, 550, 608, 616, 665, 676, 700, 748].toFinset
private theorem valid13 : ∀ m ∈ block13, checkedAt m := by decide +kernel

private def block14 : Finset ℕ := [760, 825, 836, 845, 847, 875, 950, 968].toFinset
private theorem valid14 : ∀ m ∈ block14, checkedAt m := by decide +kernel

private def block15 : Finset ℕ := [980, 990, 1064, 1125, 1216, 1225, 1309, 1330].toFinset
private theorem valid15 : ∀ m ∈ block15, checkedAt m := by decide +kernel

private def block16 : Finset ℕ := [1352, 1463, 1520, 1575, 1650, 1690, 1694, 1900].toFinset
private theorem valid16 : ∀ m ∈ block16, checkedAt m := by decide +kernel

private def block17 : Finset ℕ := [2450, 2475, 2618, 2625, 2660, 2926, 3040, 3380].toFinset
private theorem valid17 : ∀ m ∈ block17, checkedAt m := by decide +kernel

private def block18 : Finset ℕ := [3388, 3800, 4900, 4950, 5236, 5320, 5852, 6080].toFinset
private theorem valid18 : ∀ m ∈ block18, checkedAt m := by decide +kernel

private def block19 : Finset ℕ := [6760, 6776, 7600, 7875].toFinset
private theorem valid19 : ∀ m ∈ block19, checkedAt m := by decide +kernel

private def verifiedRows : Finset ℕ :=
  block0 ∪ (block1 ∪ (block2 ∪ (block3 ∪ (block4 ∪ (block5 ∪ (block6 ∪ (block7 ∪ (block8 ∪ (block9 ∪ (block10 ∪ (block11 ∪ (block12 ∪ (block13 ∪ (block14 ∪ (block15 ∪ (block16 ∪ (block17 ∪ (block18 ∪ (block19)))))))))))))))))))

private theorem verified_sound {m : ℕ} (hm : m ∈ verifiedRows) : rowTest m := by
  apply checkedAt_sound
  simp only [verifiedRows, mem_union] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact valid0 m h
  · exact valid1 m h
  · exact valid2 m h
  · exact valid3 m h
  · exact valid4 m h
  · exact valid5 m h
  · exact valid6 m h
  · exact valid7 m h
  · exact valid8 m h
  · exact valid9 m h
  · exact valid10 m h
  · exact valid11 m h
  · exact valid12 m h
  · exact valid13 m h
  · exact valid14 m h
  · exact valid15 m h
  · exact valid16 m h
  · exact valid17 m h
  · exact valid18 m h
  · exact valid19 m h

private theorem transfer_of_subset {n : ℕ} (h : factoredDivisors n ⊆ verifiedRows) :
    transferCertificate n := fun _ hm => verified_sound (h (by rwa [factoredDivisors_eq]))

private theorem transfer_4900 : transferCertificate 4900 := transfer_of_subset (by decide +kernel)
private theorem transfer_4950 : transferCertificate 4950 := transfer_of_subset (by decide +kernel)
private theorem transfer_5236 : transferCertificate 5236 := transfer_of_subset (by decide +kernel)
private theorem transfer_5320 : transferCertificate 5320 := transfer_of_subset (by decide +kernel)
private theorem transfer_5852 : transferCertificate 5852 := transfer_of_subset (by decide +kernel)
private theorem transfer_6080 : transferCertificate 6080 := transfer_of_subset (by decide +kernel)
private theorem transfer_6760 : transferCertificate 6760 := transfer_of_subset (by decide +kernel)
private theorem transfer_6776 : transferCertificate 6776 := transfer_of_subset (by decide +kernel)
private theorem transfer_7600 : transferCertificate 7600 := transfer_of_subset (by decide +kernel)
private theorem transfer_7875 : transferCertificate 7875 := transfer_of_subset (by decide +kernel)

theorem nonsolvable_eq_zero_of_mem_transferZeroOrders {n : ℕ} (hn : n ∈ transferZeroOrders) :
    gWith (fun G => ¬ Group.IsSolvable G) n = 0 := by
  simp only [transferZeroOrders, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact zero_of_transferCertificate (by decide) transfer_4900
  · exact zero_of_transferCertificate (by decide) transfer_4950
  · exact zero_of_transferCertificate (by decide) transfer_5236
  · exact zero_of_transferCertificate (by decide) transfer_5320
  · exact zero_of_transferCertificate (by decide) transfer_5852
  · exact zero_of_transferCertificate (by decide) transfer_6080
  · exact zero_of_transferCertificate (by decide) transfer_6760
  · exact zero_of_transferCertificate (by decide) transfer_6776
  · exact zero_of_transferCertificate (by decide) transfer_7600
  · exact zero_of_transferCertificate (by decide) transfer_7875

end Erdos1160.SeedThirteen
