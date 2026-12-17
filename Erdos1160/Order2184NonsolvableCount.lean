module

public import Erdos1160.Order2184MarkedAction
public import Erdos1160.NormalPrime
import Erdos1160.Order1092Count
import Erdos1160.OrderOneHundredSixtyEight
import Erdos1160.NormalPrimeActionDivisors
import Erdos1160.SmallSylowImagePrimeCounts
import Erdos1160.CumulativeTwelveSimpleDivisorSolvability
import Erdos1160.Order1092SmallQuotient
import Erdos1160.FourSylowThree
import Erdos1160.SylowCore
import all Erdos1160.Order3276And3672NormalPrimes

/-!
# The nonsolvable groups of order 2184
-/

@[expose] public section

open CategoryTheory Equiv

namespace Erdos1160

private theorem order2184_nonsolvable_cover (G : FiniteGrp.{0}) (hG : Nat.card G = 2184)
    (hns : ¬ Group.IsSolvable G) :
    HasNormalPrime 13 G ∨ HasNormalPrime 2 G ∨ HasFaithfulOrder2184SylowAction G := by
  by_cases hn : HasNormalPrime 13 G
  · exact Or.inl hn
  classical
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let P : Sylow 13 G := default
  have hP (Q : Sylow 13 G) : Nat.card Q = 13 ∧ Q.index = 168 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 168) hG (by decide)
  have hd : Nat.card (Sylow 13 G) ∣ 168 := (hP P).2 ▸ P.card_dvd_index
  have htest : ∀ d : Fin 169, (d : ℕ) ∣ 168 → (d : ℕ) ≡ 1 [MOD 13] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 14 := by decide +kernel
  have hcount : Nat.card (Sylow 13 G) = 14 := by
    rcases htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd
        (card_sylow_modEq_one 13 G) with h | h
    · let : Subsingleton (Sylow 13 G) := Finite.card_le_one_iff_subsingleton.mp h.le
      exact (hn ⟨P, P.normal_of_subsingleton, (hP P).1⟩).elim
    · exact h
  let f := MulAction.toPermHom G (Sylow 13 G)
  let H := Subgroup.normalizer (P : Set G)
  have hKH : f.ker ≤ H := by
    intro x hx
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun u : Perm (Sylow 13 G) => u P) (MonoidHom.mem_ker.mp hx)
  have hH : Nat.card H = 156 := by
    have hh := H.card_mul_index
    change Nat.card H * (Subgroup.normalizer (P : Set G)).index = _ at hh
    rw [← P.card_eq_index_normalizer, hcount, hG] at hh
    omega
  have hnot : ¬ 13 ∣ Nat.card f.ker :=
    not_dvd_card_sylow_action_ker_of_card_eq_prime (fun Q => (hP Q).1) (by rw [hcount]; decide)
  have hd156 : Nat.card f.ker ∣ 156 := hH ▸ Subgroup.card_dvd_of_le hKH
  have hd12 : Nat.card f.ker ∣ 12 :=
    ((Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 13)).mpr hnot).symm.dvd_of_dvd_mul_left
      (show Nat.card f.ker ∣ 13 * 12 from hd156)
  have hKtests : ∀ d ∈ (12 : ℕ).divisors, d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 12 := by
    decide +kernel
  rcases hKtests _ (Nat.mem_divisors.mpr ⟨hd12, by decide⟩) with h | h | h | h | h | h
  · exact Or.inr (Or.inr ⟨hcount, (MonoidHom.ker_eq_bot_iff f).mp (f.ker.eq_bot_of_card_eq h)⟩)
  · exact Or.inr (Or.inl ⟨f.ker, inferInstance, h⟩)
  · let : Fact (Nat.Prime 3) := ⟨by decide⟩
    let : Group.IsNilpotent f.ker := (IsPGroup.of_card (p := 3) (n := 1) h).isNilpotent
    have hi : Nat.card (G ⧸ f.ker) = 728 := by
      rw [← f.ker.index_eq_card, f.ker.index_eq_card_div, hG, h]
    let : Group.IsSolvable (G ⧸ f.ker) :=
      isSolvable_of_dvd_cumulativeTwelveSimpleDivisorOrder (n := 2912) (by decide)
        (FiniteGrp.of (G ⧸ f.ker)) (by change Nat.card (G ⧸ f.ker) ∣ 2912; rw [hi]; decide)
    exact (hns (Group.isSolvable_of_subgroup_quotient f.ker)).elim
  · exact Or.inl (lift_normal_prime_of_quotient hG f.ker h (by decide) (by decide +kernel)
      order546_has_normal_thirteen)
  · exact Or.inl (lift_normal_prime_of_quotient hG f.ker h (by decide) (by decide +kernel)
      order364_has_normal_thirteen)
  · exact Or.inl (lift_normal_prime_of_quotient hG f.ker h (by decide) (by decide +kernel)
      order182_has_normal_thirteen)

/-- Counting the two normal-prime cases and the faithful action bounds the nonsolvable row. -/
theorem gWith_order2184_nonsolvable_le : gWith (fun G => ¬ Group.IsSolvable G) 2184 ≤ 39953376 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let A := classesWith (HasNormalPrime 13) 2184
  let B := classesWith (HasNormalPrime 2) 2184
  let C := classesWith HasFaithfulOrder2184SylowAction 2184
  have hsub : classesWith (fun G => ¬ Group.IsSolvable G) 2184 ⊆ A ∪ B ∪ C := by
    rintro _ ⟨G, ⟨hG, hns⟩, rfl⟩
    rcases order2184_nonsolvable_cover G hG hns with h | h | h
    · exact Or.inl (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hA : A.ncard ≤ 33600 :=
    (normal_prime_classes_le_of_actions_le 13 168 24 (by decide)
      (card_actions_on_prime_le_of_divisor_bound (by decide +kernel))).trans
      (Nat.mul_le_mul_left 24 g_one_hundred_sixty_eight_le_1400)
  have hB : B.ncard ≤ 2976 :=
    (normal_prime_classes_le_of_sylow_and_divisor_bound (p := 2) (a := 2) (m := 273) (b := 1)
      (by decide) (by decide +kernel)).trans (Nat.mul_le_mul_left 8 order1092_le)
  have hC : C.ncard ≤ 39916800 := faithful_order2184_classes_le
  have hfin : (A ∪ B ∪ C).Finite :=
    ((classesWith_finite _ 2184).union (classesWith_finite _ 2184)).union (classesWith_finite _ 2184)
  calc
    _ ≤ (A ∪ B ∪ C).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ A.ncard + B.ncard + C.ncard :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
    _ ≤ 39953376 := by omega

end Erdos1160
