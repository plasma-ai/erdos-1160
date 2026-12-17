module

public import Erdos1160.Order2448SmallKernels
import Erdos1160.FiniteOddNonsolvableCounts
import Erdos1160.FourSylowThree
import Erdos1160.SylowCore

/-!
# The Sylow 17 action at nonsolvable order 2448
-/

@[expose] public section

namespace Erdos1160

def HasFaithfulOrder2448SylowAction (G : FiniteGrp.{0}) : Prop :=
  Nat.card (Sylow 17 G) = 18 ∧ Function.Injective (MulAction.toPermHom G (Sylow 17 G))

theorem order2448_nonsolvable_sylow_cases (G : FiniteGrp.{0}) (hG : Nat.card G = 2448)
    (hns : ¬ Group.IsSolvable G) :
    HasNormalPrime 2 G ∨ HasFaithfulOrder2448SylowAction G := by
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let P : Sylow 17 G := default
  have hP (Q : Sylow 17 G) : Nat.card Q = 17 ∧ Q.index = 144 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 144) hG (by decide)
  have hd : Nat.card (Sylow 17 G) ∣ 144 := (hP P).2 ▸ P.card_dvd_index
  have htest : ∀ n : Fin 145, (n : ℕ) ∣ 144 → (n : ℕ) ≡ 1 [MOD 17] →
      (n : ℕ) = 1 ∨ (n : ℕ) = 18 := by decide +kernel
  have hc : Nat.card (Sylow 17 G) = 1 ∨ Nat.card (Sylow 17 G) = 18 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 17 G)
  rcases hc with hc | hc
  · let : Subsingleton (Sylow 17 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
    let : P.toSubgroup.Normal := P.normal_of_subsingleton
    let : Group.IsNilpotent P := P.isPGroup'.isNilpotent
    let : Group.IsSolvable (G ⧸ P.toSubgroup) :=
      isSolvable_of_primeFactors_card_le_two (FiniteGrp.of (G ⧸ P.toSubgroup)) (by
        change (Nat.card (G ⧸ P.toSubgroup)).primeFactors.card ≤ 2
        rw [← P.toSubgroup.index_eq_card, (hP P).2]
        decide +kernel)
    exact (hns (Group.isSolvable_of_subgroup_quotient P.toSubgroup)).elim
  let f := MulAction.toPermHom G (Sylow 17 G)
  let N := Subgroup.normalizer (P : Set G)
  have hle : f.ker ≤ N := by
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun u : Equiv.Perm (Sylow 17 G) => u P) (MonoidHom.mem_ker.mp hg)
  have hN : Nat.card N = 136 := by
    have h := N.card_mul_index
    change Nat.card N * (Subgroup.normalizer (P : Set G)).index = _ at h
    rw [← P.card_eq_index_normalizer, hc, hG] at h
    omega
  have hk17 : ¬ 17 ∣ Nat.card f.ker :=
    not_dvd_card_sylow_action_ker_of_card_eq_prime (fun Q => (hP Q).1) (by rw [hc]; decide)
  have hk136 : Nat.card f.ker ∣ 136 := hN ▸ Subgroup.card_dvd_of_le hle
  have htest : ∀ n : Fin 137, (n : ℕ) ∣ 136 → ¬ 17 ∣ (n : ℕ) → (n : ℕ) = 1 ∨ (n : ℕ) = 2 ∨ (n : ℕ) = 4 ∨ (n : ℕ) = 8 := by
    decide +kernel
  rcases htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hk136)⟩ hk136 hk17 with hk | hk | hk | hk
  · exact Or.inr ⟨hc, (MonoidHom.ker_eq_bot_iff f).mp (f.ker.eq_bot_of_card_eq hk)⟩
  · exact Or.inl ⟨f.ker, inferInstance, hk⟩
  · exact Or.inl (order2448_normal_two_of_normal_four G hG hns f.ker hk)
  · change Nat.card f.ker = 8 at hk
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : Group.IsNilpotent f.ker := (IsPGroup.of_card (p := 2) (n := 3) hk).isNilpotent
    have hquot : Nat.card (G ⧸ f.ker) = 306 := by
      rw [← f.ker.index_eq_card, f.ker.index_eq_card_div, hG, hk]
    let : Group.IsSolvable (G ⧸ f.ker) :=
      isSolvable_of_card_proper_dvd_order612 (FiniteGrp.of (G ⧸ f.ker))
        (hquot.symm ▸ (by decide : 306 ∣ 612)) (hquot.symm ▸ (by decide : 306 < 612))
    exact (hns (Group.isSolvable_of_subgroup_quotient f.ker)).elim

end Erdos1160
