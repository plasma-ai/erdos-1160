module

public import Erdos1160.OrderSixHundredTwelveFaithful
import all Erdos1160.OrderThreeHundredSixtyNormalPrime
import Erdos1160.FourSylowThree
import Erdos1160.OrderSixtyNormalFive
import Erdos1160.OrderThirtySix
import Erdos1160.TwiceCentralPrimePowerSharp

/-!
# The group count at order 612
-/

@[expose] public section

namespace Erdos1160

private theorem order612_sylow_cases (G : FiniteGrp.{0}) (hG : Nat.card G = 612) :
    HasNormalPrime 17 G ∨ HasNormalPrime 2 G ∨ HasFaithfulOrder612SylowAction G := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let P : Sylow 17 G := default
  have hP (Q : Sylow 17 G) : Nat.card Q = 17 ∧ Q.index = 36 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 36) hG (by decide)
  have hd : Nat.card (Sylow 17 G) ∣ 36 := (hP P).2 ▸ P.card_dvd_index
  have htest : ∀ n : Fin 37, (n : ℕ) ∣ 36 → (n : ℕ) ≡ 1 [MOD 17] →
      (n : ℕ) = 1 ∨ (n : ℕ) = 18 := by decide +kernel
  have hc : Nat.card (Sylow 17 G) = 1 ∨ Nat.card (Sylow 17 G) = 18 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 17 G)
  rcases hc with hc | hc
  · let : Subsingleton (Sylow 17 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  let f := MulAction.toPermHom G (Sylow 17 G)
  let N := Subgroup.normalizer (P : Set G)
  have hle : f.ker ≤ N := by
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun u : Equiv.Perm (Sylow 17 G) => u P) (MonoidHom.mem_ker.mp hg)
  have hN : Nat.card N = 34 := by
    have h := N.card_mul_index
    change Nat.card N * (Subgroup.normalizer (P : Set G)).index = _ at h
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    omega
  have hk17 : ¬ 17 ∣ Nat.card f.ker :=
    not_dvd_card_sylow_action_ker_of_card_eq_prime (fun Q => (hP Q).1) (by rw [hc]; decide)
  have hk34 : Nat.card f.ker ∣ 34 := hN ▸ Subgroup.card_dvd_of_le hle
  have htest : ∀ n : Fin 35, (n : ℕ) ∣ 34 → ¬ 17 ∣ (n : ℕ) → (n : ℕ) = 1 ∨ (n : ℕ) = 2 := by
    decide +kernel
  rcases htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hk34)⟩ hk34 hk17 with hk | hk
  · exact Or.inr (Or.inr ⟨hc, (MonoidHom.ker_eq_bot_iff f).mp (f.ker.eq_bot_of_card_eq hk)⟩)
  · exact Or.inr (Or.inl ⟨f.ker, inferInstance, hk⟩)

private theorem order612_normal_two_count_le : gWith (HasNormalPrime 2) 612 ≤ 128 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h : gWith (HasNormalPrime 2) (2 * 306) ≤ 2 * g 306 := by
    apply normal_prime_le_of_fixed_quotient_bound 2 306 2
    intro Q hQ
    have hAction : Nat.card (Q →* MulAut (CyclicPrime 2)) ≤ 1 := by
      have h := card_monoidHom_le_pow_rank (P := Q) (Q := MulAut (CyclicPrime 2))
      rw [cyclicPrime_aut_card, show (2 : ℕ) - 1 = 1 by decide, one_pow] at h
      exact h
    have h := prime_kernel_extensions_le_of_sylow_restriction 2 153 1 1 Q hQ (by decide) hAction
    rw [hQ] at h
    exact h
  exact h.trans (Nat.mul_le_mul_left 2 g_three_hundred_six_le_64)

private theorem order612_normal_seventeen_count_le : gWith (HasNormalPrime 17) 612 ≤ 200 := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h := normal_prime_classes_le_of_actions_le 17 36 4 (by decide) (fun Q hQ => by
    let P : Sylow 3 Q := default
    have hP : Nat.card P = 9 ∧ P.index = 4 :=
      sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 4) hQ (by decide)
    exact (card_actions_on_prime_le_index_of_coprime 17 (P : Subgroup Q)
      (by rw [hP.1]; decide)).trans_eq hP.2)
  exact h.trans (Nat.mul_le_mul_left 4 g_thirty_six_le_fifty)

/-- At most 10322248 isomorphism classes of groups have order 612. -/
theorem g_six_hundred_twelve_le : g 612 ≤ 10322248 := by
  let A := classesWith (HasNormalPrime 17) 612
  let B := classesWith (HasNormalPrime 2) 612
  let C := classesWith HasFaithfulOrder612SylowAction 612
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = 612} ⊆ A ∪ (B ∪ C) := by
    rintro _ ⟨G, hG, rfl⟩
    rcases order612_sylow_cases G hG with h | h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr (Or.inl ⟨G, ⟨hG, h⟩, rfl⟩)
    · exact Or.inr (Or.inr ⟨G, ⟨hG, h⟩, rfl⟩)
  calc
    _ ≤ (A ∪ (B ∪ C)).ncard :=
      Set.ncard_le_ncard hcover ((classesWith_finite _ _).union
        ((classesWith_finite _ _).union (classesWith_finite _ _)))
    _ ≤ A.ncard + (B.ncard + C.ncard) :=
      (Set.ncard_union_le _ _).trans (Nat.add_le_add_left (Set.ncard_union_le _ _) _)
    _ ≤ _ := Nat.add_le_add order612_normal_seventeen_count_le
      (Nat.add_le_add order612_normal_two_count_le gWith_faithful_order_six_hundred_twelve_sylow_action_le)

end Erdos1160

/--
info: 'Erdos1160.g_six_hundred_twelve_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_six_hundred_twelve_le
