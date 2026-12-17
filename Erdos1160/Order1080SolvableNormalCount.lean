module

public import Erdos1160.NormalPrime

import Erdos1160.NormalAbelianHallCount
import Erdos1160.OrderFiveHundredForty
import Erdos1160.OrderOneTwentySharp
import Erdos1160.OrderThreeHundredSixtySharp
import Erdos1160.OrderTwoHundredSixteen
import Erdos1160.PrimeCofactor
import Erdos1160.PrimeSquareAutOrder
import Erdos1160.SylowCore
import Erdos1160.TwiceCentralPrimePowerSharp
import all Erdos1160.FullIndexPrimeSylowCount
import all Erdos1160.OrderThreeHundredSixtyNormalPrime
import all Erdos1160.OrderThreeHundredSixtySolvableNormal

/-!
# Order 1080 with a nontrivial solvable normal subgroup

The solvable normal subgroup supplies a prime-power normal kernel. Kernels
of order eight or twenty-seven lift a characteristic Sylow five subgroup
from a normal preimage. For kernels of order two, three, four, and nine,
restriction to a Sylow subgroup of the quotient bounds the extensions.
-/

@[expose] public section

namespace Erdos1160

private theorem prime_power_cases_of_divides_order1080 {p r : ℕ} (hp : p.Prime)
    (hr : 0 < r) (hd : p ^ r ∣ 1080) :
    (p = 2 ∧ (r = 1 ∨ r = 2 ∨ r = 3)) ∨
      (p = 3 ∧ (r = 1 ∨ r = 2 ∨ r = 3)) ∨ (p = 5 ∧ r = 1) := by
  have hpd : p ∣ 1080 := (pow_one p ▸ pow_dvd_pow p (show 1 ≤ r by omega)).trans hd
  have hfactor : p ∣ 2 ^ 3 * 3 ^ 3 * 5 := hpd
  have heq {q : ℕ} (hq : q.Prime) (hdq : p ∣ q) : p = q :=
    ((Nat.dvd_prime hq).mp hdq).resolve_left hp.ne_one
  rcases hp.dvd_mul.mp hfactor with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · have hp2 := heq Nat.prime_two (hp.dvd_of_dvd_pow h)
      subst p
      have hl : ¬ 4 ≤ r := fun hl => (by decide : ¬ 2 ^ 4 ∣ 1080) ((pow_dvd_pow 2 hl).trans hd)
      exact Or.inl ⟨rfl, by omega⟩
    · have hp3 := heq Nat.prime_three (hp.dvd_of_dvd_pow h)
      subst p
      have hl : ¬ 4 ≤ r := fun hl => (by decide : ¬ 3 ^ 4 ∣ 1080) ((pow_dvd_pow 3 hl).trans hd)
      exact Or.inr (Or.inl ⟨rfl, by omega⟩)
  · have hp5 := heq Nat.prime_five h
    subst p
    have hl : ¬ 2 ≤ r := fun hl => (by decide : ¬ 5 ^ 2 ∣ 1080) ((pow_dvd_pow 5 hl).trans hd)
    exact Or.inr (Or.inr ⟨rfl, by omega⟩)

private theorem order1080_unique_five {G : Type*} [Group G] [Finite G] {m : ℕ}
    (hm : m = 8 ∨ m = 27) (hG : Nat.card G = 5 * m) :
    ∃ W : Subgroup G, W.Normal ∧ Nat.card W = 5 := by
  apply exists_normal_prime_of_unique_sylow_count Nat.prime_five _ _ hG
  · rcases hm with rfl | rfl <;> decide
  · intro d hd he
    have hmle : m ≤ 27 := by omega
    have hmpos : 0 < m := by omega
    have htest : ∀ d : Fin 28, ((d : ℕ) ∣ 8 ∨ (d : ℕ) ∣ 27) →
        (d : ℕ) ≡ 1 [MOD 5] → (d : ℕ) = 1 := by decide +kernel
    have hdiv : d ∣ 8 ∨ d ∣ 27 := by
      rcases hm with rfl | rfl
      · exact Or.inl hd
      · exact Or.inr hd
    exact htest ⟨d, Nat.lt_succ_of_le ((Nat.le_of_dvd hmpos hd).trans hmle)⟩
      hdiv he

private theorem order1080_normal_five_of_hall_kernel (G : FiniteGrp.{0})
    (hG : Nat.card G = 1080) (K : Subgroup G) [K.Normal]
    (hK : Nat.card K = 8 ∨ Nat.card K = 27) : HasNormalPrime 5 G := by
  have hQ : Nat.card (G ⧸ K) = 5 * 8 ∨ Nat.card (G ⧸ K) = 5 * 27 := by
    rcases hK with hk | hk
    · exact Or.inr (by rw [← K.index_eq_card, K.index_eq_card_div, hG, hk])
    · exact Or.inl (by rw [← K.index_eq_card, K.index_eq_card_div, hG, hk])
  obtain ⟨R, hRn, hR⟩ : ∃ R : Subgroup (G ⧸ K), R.Normal ∧ Nat.card R = 5 := by
    rcases hQ with h | h
    · exact order1080_unique_five (Or.inl rfl) h
    · exact order1080_unique_five (Or.inr rfl) h
  let L := R.comap (QuotientGroup.mk' K)
  let : L.Normal := hRn.comap (QuotientGroup.mk' K)
  have hi : L.index = 8 ∨ L.index = 27 := by
    change (R.comap (QuotientGroup.mk' K)).index = 8 ∨
      (R.comap (QuotientGroup.mk' K)).index = 27
    rw [R.index_comap_of_surjective (QuotientGroup.mk'_surjective K), R.index_eq_card_div, hR]
    rcases hQ with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
  have hL : Nat.card L = 5 * 8 ∨ Nat.card L = 5 * 27 := by
    have h := L.card_mul_index
    rcases hi with hi | hi
    · rw [hi, hG] at h
      exact Or.inr (by omega)
    · rw [hi, hG] at h
      exact Or.inl (by omega)
  obtain ⟨W, hWn, hW⟩ : ∃ W : Subgroup L, W.Normal ∧ Nat.card W = 5 := by
    rcases hL with h | h
    · exact order1080_unique_five (Or.inl rfl) h
    · exact order1080_unique_five (Or.inr rfl) h
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let S : Sylow 5 L := Sylow.ofCard W (by
    rcases hL with h | h <;> rw [hW, h] <;> decide +kernel)
  let : W.Characteristic := S.characteristic_of_normal hWn
  exact ⟨W.map L.subtype, inferInstance, (Subgroup.card_map_of_injective L.subtype_injective).trans hW⟩

private theorem order1080_solvable_normal_cases (G : FiniteGrp.{0}) (hG : Nat.card G = 1080)
    (K : Subgroup G) [K.Normal] [Group.IsSolvable K] (hK : K ≠ ⊥) :
    HasNormalPrime 2 G ∨ HasNormalPrime 3 G ∨ HasNormalPrime 5 G ∨
      (∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4) ∨
      (∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) := by
  obtain ⟨N, p, r, hN, hp, hr, hcard, _⟩ :=
    exists_normal_prime_exponent_of_nontrivial_solvable_normal K hK
  have hd : p ^ r ∣ 1080 := hcard ▸ hG ▸ N.card_subgroup_dvd_card
  let : N.Normal := hN
  rcases prime_power_cases_of_divides_order1080 hp hr hd with
    ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨N, hN, hcard⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨N, hN, hcard⟩)))
  · exact Or.inr (Or.inr (Or.inl (order1080_normal_five_of_hall_kernel G hG N (Or.inl hcard))))
  · exact Or.inr (Or.inl ⟨N, hN, hcard⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨N, hN, hcard⟩)))
  · exact Or.inr (Or.inr (Or.inl (order1080_normal_five_of_hall_kernel G hG N (Or.inr hcard))))
  · exact Or.inr (Or.inr (Or.inl ⟨N, hN, hcard⟩))

private theorem order1080_normal_two_le : gWith (HasNormalPrime 2) 1080 ≤ 461848800 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := normal_prime_le_of_fixed_quotient_bound 2 540 8 fun Q hQ => by
    have hAction : Nat.card (Q →* MulAut (CyclicPrime 2)) ≤ 1 := by
      have ha := card_monoidHom_le_pow_rank (P := Q) (Q := MulAut (CyclicPrime 2))
      rw [cyclicPrime_aut_card, show (2 : ℕ) - 1 = 1 by decide, one_pow] at ha
      exact ha
    have hext := prime_kernel_extensions_le_of_sylow_restriction 2 135 2 1 Q hQ (by decide) hAction
    rw [hQ] at hext
    exact hext
  exact h.trans (Nat.mul_le_mul_left 8 g_five_hundred_forty_le)

private theorem order1080_normal_three_le : gWith (HasNormalPrime 3) 1080 ≤ 492815232 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := normal_prime_le_of_fixed_quotient_bound 3 360 1728 fun Q hQ => by
    have hrank : Group.rank Q ≤ 6 := by
      apply (rank_le_prime_factor_length Q).trans
      rw [hQ]
      decide +kernel
    have hAction : Nat.card (Q →* MulAut (CyclicPrime 3)) ≤ 64 := by
      have ha := card_monoidHom_le_pow_rank (P := Q) (Q := MulAut (CyclicPrime 3))
      rw [cyclicPrime_aut_card] at ha
      exact ha.trans (Nat.pow_le_pow_right (by decide : 0 < 3 - 1) hrank)
    have hext := prime_kernel_extensions_le_of_sylow_restriction 3 40 2 64 Q hQ (by decide) hAction
    rw [hQ] at hext
    exact hext
  exact h.trans (Nat.mul_le_mul_left 1728 g_three_hundred_sixty_le_285194)

private theorem order1080_normal_five_le : gWith (HasNormalPrime 5) 1080 ≤ 3055752 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  exact (normal_prime_classes_le 5 216 (by decide)).trans
    (Nat.mul_le_mul_left 216 g_two_hundred_sixteen_le)

private theorem order1080_normal_extension_le {k q B : ℕ} (hk : 0 < k) (hkq : k * q = 1080)
    (hB : ∀ Q : FiniteGrp.{0}, Nat.card Q = q → gWith (ExtensionOfKernelOrder k Q) 1080 ≤ B) :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = k) 1080 ≤
      g q * B := by
  let A (G : FiniteGrp.{0}) := ∃ N : Subgroup G, N.Normal ∧ Nat.card N = k
  let C (G : FiniteGrp.{0}) := ∃ Q : FiniteGrp.{0}, Nat.card Q = q ∧ True ∧ ExtensionOfKernelOrder k Q G
  have hcover : classesWith A 1080 ⊆ classesWith C 1080 := by
    rintro _ ⟨G, ⟨hG, N, hNnormal, hN⟩, rfl⟩
    let : N.Normal := hNnormal
    have hQ : Nat.card (G ⧸ N) = q := by
      have h := N.card_mul_index
      rw [N.index_eq_card, hN, hG, ← hkq] at h
      exact Nat.mul_left_cancel hk h
    exact ⟨G, ⟨hG, FiniteGrp.of (G ⧸ N), hQ, trivial,
      hN ▸ extensionOfKernelOrder_of_quotient N (MulEquiv.refl _)⟩, rfl⟩
  have h := gWith_extensionOfKernelOrder_by_restricted_quotient_le (fun _ => True)
    k q B (fun Q hQ _ => hkq.symm ▸ hB Q hQ)
  have hg : gWith (fun _ => True) q = g q := by simp [gWith, g]
  rw [hg, hkq] at h
  exact (Set.ncard_le_ncard hcover (classesWith_finite C 1080)).trans h

private theorem order1080_fixed_prime_square_extensions_le {p a m A d : ℕ} [Fact p.Prime]
    (Q : FiniteGrp.{0}) (hQ : Nat.card Q = p ^ a * m) (hm : ¬ p ∣ m)
    (htotal : p ^ 2 * Nat.card Q = 1080) (hd : Group.rank Q ≤ d)
    (hA : (p ^ 2 - 1) * (p ^ 2 - p) = A) (hApos : 0 < A) :
    gWith (ExtensionOfKernelOrder (p ^ 2) Q) 1080 ≤ 2 * (A ^ d * (p ^ 2) ^ (a + 1).choose 2) := by
  let P : Sylow p Q := default
  have ⟨hP, hidx⟩ := sylow_card_index_of_card_eq_prime_pow_mul P hQ hm
  have hp : p.Prime := Fact.out
  have h := gWith_by_kernel_le (fun N E => Nonempty (GroupExtension N E Q)) (p ^ 2) 1080
    (A ^ d * (p ^ 2) ^ (a + 1).choose 2)
  refine (h (fun N N' E e hS => ⟨changeKernel e hS.some⟩) ?_).trans_eq ?_
  · intro N hN
    let : IsMulCommutative N := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := p) hN
    let : CommGroup N := { (inferInstance : Group N) with mul_comm := IsMulCommutative.is_comm.comm }
    let : Finite (MulAut N) := Finite.of_injective
      (fun e : MulAut N => (e : N → N)) DFunLike.coe_injective
    have hAut : Nat.card (MulAut N) ≤ A :=
      Nat.le_of_dvd hApos (hA ▸ card_mulAut_prime_square_dvd hp hN)
    have hAction : Nat.card (Q →* MulAut N) ≤ A ^ d := calc
      _ ≤ Nat.card (MulAut N) ^ Group.rank Q := card_monoidHom_le_card_pow_rank
      _ ≤ A ^ Group.rank Q := Nat.pow_le_pow_left hAut _
      _ ≤ A ^ d := Nat.pow_le_pow_right hApos hd
    have hcop : (Nat.card N).Coprime (P : Subgroup Q).index := by
      rw [hN, hidx]
      exact (hp.coprime_iff_not_dvd.mpr hm).pow_left 2
    have hbound := gWith_abelian_extension_le_of_action_cover N Q (P : Subgroup Q) hP hcop
      Set.univ (fun _ _ => ⟨1, Set.mem_univ _⟩)
    rw [Nat.card_coe_set_eq, Set.ncard_univ, hN, htotal] at hbound
    exact hbound.trans (Nat.mul_le_mul_right _ hAction)
  · rw [g_prime_sq hp]

private theorem order1080_normal_four_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4) 1080 ≤
      7464960 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := order1080_normal_extension_le (k := 4) (q := 270) (B := 62208)
    (by decide) (by decide) fun Q hQ => by
      have hrank : Group.rank Q ≤ 5 := by
        apply (rank_le_prime_factor_length Q).trans
        rw [hQ]
        decide +kernel
      exact order1080_fixed_prime_square_extensions_le (p := 2) (a := 1) (m := 135) (A := 6)
        Q hQ (by decide) (by rw [hQ]; decide) hrank (by decide) (by decide)
  exact h.trans (Nat.mul_le_mul_right 62208 g_two_hundred_seventy_le_120)

private theorem order1080_normal_nine_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 1080 ≤
      220150628352 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := order1080_normal_extension_le (k := 9) (q := 120) (B := 4586471424)
    (by decide) (by decide) fun Q hQ => by
      have hrank : Group.rank Q ≤ 5 := by
        apply (rank_le_prime_factor_length Q).trans
        rw [hQ]
        decide +kernel
      exact order1080_fixed_prime_square_extensions_le (p := 3) (a := 1) (m := 40) (A := 48)
        Q hQ (by decide) (by rw [hQ]; decide) hrank (by decide) (by decide)
  exact h.trans (Nat.mul_le_mul_right 4586471424 g_one_hundred_twenty_le_forty_eight)

/-- At most 221,115,813,096 classes at order 1080 have a nontrivial solvable normal subgroup. -/
theorem gWith_order1080_nontrivial_solvable_normal_le :
    gWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Group.IsSolvable N)
      1080 ≤ 221115813096 := by
  let A := classesWith (HasNormalPrime 2) 1080
  let B := classesWith (HasNormalPrime 3) 1080
  let C := classesWith (HasNormalPrime 5) 1080
  let D := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 4) 1080
  let E := classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 9) 1080
  have hcover : classesWith (fun G : FiniteGrp.{0} => ∃ N : Subgroup G,
      N.Normal ∧ N ≠ ⊥ ∧ Group.IsSolvable N) 1080 ⊆ A ∪ (B ∪ (C ∪ (D ∪ E))) := by
    rintro _ ⟨G, ⟨hG, K, hK, hne, hS⟩, rfl⟩
    let : K.Normal := hK
    let : Group.IsSolvable K := hS
    rcases order1080_solvable_normal_cases G hG K hne with h | h | h | h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩)))
  have hfin : (A ∪ (B ∪ (C ∪ (D ∪ E)))).Finite :=
    (classesWith_finite _ _).union ((classesWith_finite _ _).union
      ((classesWith_finite _ _).union ((classesWith_finite _ _).union (classesWith_finite _ _))))
  have hA : A.ncard ≤ 461848800 := order1080_normal_two_le
  have hB : B.ncard ≤ 492815232 := order1080_normal_three_le
  have hC : C.ncard ≤ 3055752 := order1080_normal_five_le
  have hD : D.ncard ≤ 7464960 := order1080_normal_four_le
  have hE : E.ncard ≤ 220150628352 := order1080_normal_nine_le
  have h₁ := Set.ncard_union_le A (B ∪ (C ∪ (D ∪ E)))
  have h₂ := Set.ncard_union_le B (C ∪ (D ∪ E))
  have h₃ := Set.ncard_union_le C (D ∪ E)
  have h₄ := Set.ncard_union_le D E
  exact (Set.ncard_le_ncard hcover hfin).trans (by omega)

end Erdos1160

/-- info: 'Erdos1160.gWith_order1080_nontrivial_solvable_normal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_order1080_nontrivial_solvable_normal_le
