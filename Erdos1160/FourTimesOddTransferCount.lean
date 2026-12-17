module

public import Erdos1160.CyclicBinarySylowCount
public import Erdos1160.NormalSolvableHall

import Erdos1160.OrderFourAndSix
import Erdos1160.OrderFourAutomorphismInvolutions
import Erdos1160.SolvableOddAutomorphism
import Erdos1160.SylowCore
import OddOrder.FeitThompson

/-! # Transfer and split counts for orders four times an odd integer -/

@[expose] public section

open CategoryTheory Subgroup

namespace Erdos1160

/-- When `q` is odd and not divisible by three, every group of order `4q`
has a normal subgroup of order `q`. -/
theorem exists_normal_odd_hall_of_card_four_mul {G : Type*} [Group G] [Finite G] {q : ℕ}
    (hq : Odd q) (h3 : ¬ 3 ∣ q) (hG : Nat.card G = 4 * q) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = q := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  obtain ⟨hP, hindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul P (a := 2)
    hG hq.not_two_dvd_nat
  let : IsMulCommutative P := IsPGroup.isMulCommutative_of_card_eq_prime_sq hP
  let N := normalizer (P : Set G)
  let C := centralizer (P : Set G)
  have hdiv : C.relIndex N ∣ Nat.card (MulAut P) := by
    have h := card_dvd_of_injective _ (QuotientGroup.kerLift_injective P.normalizerMonoidHom)
    rwa [normalizerMonoidHom_ker, ← index, ← relIndex] at h
  have h6 : C.relIndex N ∣ 6 := hdiv.trans (card_mulAut_order_four_dvd_six hP)
  have hqdiv : C.relIndex N ∣ q := hindex ▸
    (relIndex_dvd_of_le_left N P.le_centralizer).trans (relIndex_dvd_index_of_le le_normalizer)
  have hcop : q.Coprime 6 :=
    (Nat.coprime_two_right.mpr hq).mul_right (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  have hcentral : N ≤ C := relIndex_eq_one.mp (Nat.eq_one_of_dvd_coprimes hcop hqdiv h6)
  let f := MonoidHom.transferSylow P hcentral
  have hcomp := MonoidHom.ker_transferSylow_isComplement' P hcentral
  exact ⟨f.ker, inferInstance, hcomp.index_eq_card.symm.trans hindex⟩

/-- At a fixed kernel, the cyclic and Klein four complements use at most
one and two Sylow-automorphism generator images respectively. -/
theorem gWith_four_complement_split_le_of_sylow_aut
    (K : FiniteGrp.{0}) (n : ℕ) (S : Sylow 2 (MulAut K)) :
    gWith (fun G => ∃ P : FiniteGrp.{0}, Nat.card P = 4 ∧ HasSplitPresentation K P G) n ≤
      Nat.card S + (Nat.card S) ^ 2 := by
  let A := FiniteGrp.of (Multiplicative (ZMod 4))
  let B := FiniteGrp.of (Multiplicative (ZMod 2 × ZMod 2))
  have hA : Nat.card A = 4 := by
    change Nat.card (Multiplicative (ZMod 4)) = 4
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hB : Nat.card B = 4 := by
    change Nat.card (Multiplicative (ZMod 2 × ZMod 2)) = 4
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod]
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : IsCyclic A := inferInstanceAs (IsCyclic (Multiplicative (ZMod 4)))
  have hca : gWith (HasSplitPresentation K A) n ≤ Nat.card S :=
    gWith_cyclic_prime_power_split_le_of_sylow_aut K A n (IsPGroup.of_card (n := 2) hA) S
  have hcb : gWith (HasSplitPresentation K B) n ≤ (Nat.card S) ^ 2 :=
    gWith_split_le_of_sylow_aut K B n (Nat.card S) 2 (IsPGroup.of_card (n := 2) hB)
      (rank_le_of_card_two_pow B hB) S le_rfl Nat.card_pos
  have hcover : classesWith (fun G => ∃ P : FiniteGrp.{0}, Nat.card P = 4 ∧
      HasSplitPresentation K P G) n ⊆ classesWith (HasSplitPresentation K A) n ∪
        classesWith (HasSplitPresentation K B) n := by
    rintro _ ⟨G, ⟨hG, P, hP, φ, ⟨e⟩⟩, rfl⟩
    rcases order_four_models P hP with h | h
    · obtain ⟨u₀⟩ := h
      let u : P ≃* A := u₀
      exact Or.inl ⟨G, ⟨hG, _, ⟨e.trans (SemidirectProduct.congr' (MulEquiv.refl K) u)⟩⟩, rfl⟩
    · obtain ⟨u₀⟩ := h
      let u : P ≃* B := u₀
      exact Or.inr ⟨G, ⟨hG, _, ⟨e.trans (SemidirectProduct.congr' (MulEquiv.refl K) u)⟩⟩, rfl⟩
  exact (Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add hca hcb))

/-- Under a uniform automorphism Sylow bound, the normal odd Hall family at
order `4q` is bounded by the sum of the two complement allowances. -/
theorem gWith_four_mul_normal_solvable_le_of_sylow_aut_bound {q B : ℕ} (hq : Odd q)
    (hB : ∀ K : FiniteGrp.{0}, Nat.card K = q → ∀ S : Sylow 2 (MulAut K), Nat.card S ≤ B) :
    gWith (HasNormalSolvable q) (4 * q) ≤ (B + B ^ 2) * g q := by
  let F (K G : FiniteGrp.{0}) := ∃ P : FiniteGrp.{0}, Nat.card P = 4 ∧ HasSplitPresentation K P G
  have hcount : gWith (fun G => ∃ K : FiniteGrp.{0}, Nat.card K = q ∧ F K G) (4 * q) ≤
      g q * (B + B ^ 2) := by
    apply gWith_by_kernel_le
    · rintro K K' G e ⟨P, hP, φ, ⟨u⟩⟩
      exact ⟨P, hP, _, ⟨u.trans (SemidirectProduct.congr' e.symm (MulEquiv.refl P))⟩⟩
    · intro K hK
      let S : Sylow 2 (MulAut K) := default
      have h := hB K hK S
      exact (gWith_four_complement_split_le_of_sylow_aut K _ S).trans
        (Nat.add_le_add h (Nat.pow_le_pow_left h 2))
  have hcover : classesWith (HasNormalSolvable q) (4 * q) ⊆
      classesWith (fun G => ∃ K : FiniteGrp.{0}, Nat.card K = q ∧ F K G) (4 * q) := by
    rintro _ ⟨G, ⟨hG, K, hnormal, _, hK⟩, rfl⟩
    let : K.Normal := hnormal
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let P : Sylow 2 G := default
    have hP : Nat.card P = 4 :=
      (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) hG hq.not_two_dvd_nat).1
    have hcomp : K.IsComplement' (P : Subgroup G) := isComplement'_of_coprime
      (by rw [hK, hP, hG, Nat.mul_comm])
      (by rw [hK, hP]; exact (Nat.coprime_two_right.mpr hq).pow_right 2)
    exact ⟨G, ⟨hG, FiniteGrp.of K, hK, FiniteGrp.of P, hP, _,
      ⟨(SemidirectProduct.mulEquivSubgroup hcomp).symm⟩⟩, rfl⟩
  rw [Nat.mul_comm (B + B ^ 2)]
  exact (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans hcount

/-- For odd `q` coprime to three, the number of groups of order `4q` is
at most `(q^2 + q^4) * g q`. -/
theorem g_four_mul_odd_le_of_not_three_dvd {q : ℕ} (hq : Odd q) (h3 : ¬ 3 ∣ q) :
    g (4 * q) ≤ (q ^ 2 + q ^ 4) * g q := by
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 4 * q} ⊆
      classesWith (HasNormalSolvable q) (4 * q) := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨K, hnormal, hK⟩ := exists_normal_odd_hall_of_card_four_mul hq h3 hG
    exact ⟨G, ⟨hG, K, hnormal, OddOrder.feitThompson (hK ▸ hq), hK⟩, rfl⟩
  refine (Set.ncard_le_ncard hcover (classesWith_finite _ _)).trans ?_
  rw [show q ^ 4 = (q ^ 2) ^ 2 by rw [← pow_mul]]
  apply gWith_four_mul_normal_solvable_le_of_sylow_aut_bound hq
  intro K hK S
  have hodd : Odd (Nat.card K) := hK ▸ hq
  let : Group.IsSolvable K := OddOrder.feitThompson hodd
  exact (card_sylow_two_mulAut_odd_solvable_le hodd S).trans_eq (by rw [hK])

end Erdos1160

/-- info: 'Erdos1160.exists_normal_odd_hall_of_card_four_mul' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.exists_normal_odd_hall_of_card_four_mul

/-- info: 'Erdos1160.g_four_mul_odd_le_of_not_three_dvd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_four_mul_odd_le_of_not_three_dvd
