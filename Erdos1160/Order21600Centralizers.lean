module

public import Erdos1160.FiveLineCentralizer
public import Erdos1160.Order21600Lines
public import Erdos1160.Order300Normalizer
public import Erdos1160.SharedFiveCounts

/-!
# Centralizers of shared elements at order 21600

A shared cyclic subgroup of order five has centralizer of order 300.
Indeed the larger possibility, 600, would force the normalizer of the
Sylow subgroup to fix a nonidentity element. The action at order 300
then supplies a nonidentity automorphism fixing each shared element.
-/

@[expose] public section

open Subgroup
open Erdos1160.SeedFourteen

namespace Erdos1160.Order21600

local instance centralizerFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

variable {G : Type} [Group G] [Finite G] [IsSimpleGroup G]

theorem normalizer_card (hG : Nat.card G = 21600) (hns : ¬ Group.IsSolvable G)
    (P : Sylow 5 G) : Nat.card (normalizer (P : Set G)) = 100 := by
  have h := (normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, five_card hG hns, hG] at h
  omega

theorem shared_stabilizer (hG : Nat.card G = 21600) (hns : ¬ Group.IsSolvable G)
    (P : Sylow 5 G) (x : P) (hx : x ∈ SharedFiveElements P) :
    ∃ a ∈ P.toSubgroup.normalizerMonoidHom.range, a ≠ 1 ∧ a x = x := by
  have size (S : Sylow 5 G) : Nat.card S = 25 :=
    (sylow_card_index_of_card_eq_prime_pow_mul S (a := 2) (k := 864) hG (by decide)).1
  obtain ⟨hne, Q, hQP, hxQ⟩ := hx
  let L := P.toSubgroup ⊓ Q.toSubgroup
  let C := centralizer (L : Set G)
  have hL := (shared_five_generator_of_card size P x hne Q hQP hxQ).2
  obtain ⟨hs, _, hd⟩ := pair_data hG hns P Q hQP.symm hL
  have hle (S : Sylow 5 G) (h : L ≤ S.toSubgroup) : S.toSubgroup ≤ C := by
    let : IsMulCommutative S := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (size S)
    exact le_centralizer_iff.mp (h.trans S.le_centralizer)
  have hp := hle P inf_le_left
  have hq := hle Q inf_le_right
  have hC : Nat.card C = 300 := by
    have hdiv := (card_dvd_of_le (centralizer_le_normalizer (L : Set G))).trans hd
    have hne' : Nat.card C ≠ 600 := five_line_centralizer_ne (by rw [hG]; decide)
      P (size P) L inf_le_left hL hs (normalizer_card hG hns P) hd
    have h25 := (size P) ▸ card_dvd_of_le hp
    have htab : ∀ d ∈ (600 : ℕ).divisors, 25 ∣ d → d ≠ 600 → d = 300 ∨
        (d ∣ 300 ∧ d < 300) ∨ d = 200 := by decide +kernel
    rcases htab _ (Nat.mem_divisors.mpr ⟨hdiv, by decide⟩) h25 hne' with h | h | h
    · exact h
    · exact (false_of_two_sylow_five_small_overgroup (size P) hQP.symm C hp hq (Or.inl h)).elim
    · let A := P.subtype hp
      have hi := (sylow_card_index_of_card_eq_prime_pow_mul A (a := 2) (k := 8) h (by decide)).2
      have h1 : Nat.card (Sylow 5 C) = 1 := by
        have ht : ∀ d ∈ (8 : ℕ).divisors, d ≡ 1 [MOD 5] → d = 1 := by decide
        exact ht _ (Nat.mem_divisors.mpr ⟨hi ▸ A.card_dvd_index, by decide⟩)
          (card_sylow_modEq_one 5 C)
      let : Subsingleton (Sylow 5 C) := Finite.card_le_one_iff_subsingleton.mp h1.le
      exact (hQP (Sylow.subtype_injective (Subsingleton.elim (Q.subtype hq) A))).elim
  let A := P.subtype hp
  obtain ⟨u, hu, hn⟩ := Set.not_subset.mp
    (order300_normalizer_moves hC A (Q.subtype hq) (fun e => hQP (Sylow.subtype_injective e.symm)))
  have hu' : (u : G) ∈ normalizer (P : Set G) := by
    change u ∈ (normalizer (P.toSubgroup : Set G)).subgroupOf C
    rw [subgroupOf_normalizer_eq hp]
    exact hu
  let v : normalizer (P : Set G) := ⟨u, hu'⟩
  refine ⟨P.toSubgroup.normalizerMonoidHom v, ⟨v, rfl⟩, ?_, ?_⟩
  · intro he
    have hv : v ∈ P.toSubgroup.normalizerMonoidHom.ker := MonoidHom.mem_ker.mpr he
    rw [normalizerMonoidHom_ker] at hv
    have hc : (u : G) ∈ centralizer (P : Set G) := hv
    apply hn
    exact mem_centralizer_iff.mpr fun z hz =>
      Subtype.ext (mem_centralizer_iff.mp hc z hz)
  · apply Subtype.ext
    change (u : G) * (x : G) * (u : G)⁻¹ = (x : G)
    exact mul_inv_eq_iff_eq_mul.mpr
      (mem_centralizer_iff.mp u.property x ⟨x.property, hxQ⟩).symm

end Erdos1160.Order21600
