module

public import Erdos1160.OddPartThreeSplitCount
public import Erdos1160.Order1920CoreQuotientCount

import Erdos1160.HigmanThirdLayerRankOneUnion
import Erdos1160.SolvableOddCoreGenerators
import Mathlib.Data.Fin.VecNotation

/-!
# The Sylow cases at order 3840

Outside the normal Sylow and nonsolvable families, the binary core has
order 128, 64, or 32. Its quotient has a normal Hall subgroup of order
fifteen and has no nontrivial normal two-subgroup.
-/

@[expose] public section

open CategoryTheory Finset Subgroup

namespace Erdos1160

/-- A mixed order-3840 group with binary core quotient of order `2 ^ b * 15`. -/
def Order3840MixedCore (b : ℕ) (E : FiniteGrp.{0}) : Prop :=
  ∃ N : FiniteGrp.{0}, Nat.card N = 2 ^ (8 - b) ∧
    ∃ Q : FiniteGrp.{0}, Nat.card Q = 2 ^ b * 15 ∧
      (Group.IsSolvable Q ∧ ∀ K : Subgroup Q, K.Normal → IsPGroup 2 K → K = ⊥) ∧
      Order1920CoreExtension N Q E

/-- The Sylow two subgroup of the core quotient needs at most two generators. -/
theorem order3840_core_quotient_generators (Q : FiniteGrp.{0}) (b : ℕ)
    (hQ : Nat.card Q = 2 ^ b * 15) (hsolv : Group.IsSolvable Q)
    (hfree : ∀ K : Subgroup Q, K.Normal → IsPGroup 2 K → K = ⊥) (T : Sylow 2 Q) :
    ∃ z : Fin (min b 2) → T, Subgroup.closure (Set.range z) = ⊤ := by
  let : Group.IsSolvable Q := hsolv
  exact exists_generators_sylow_two_of_solvable_odd_nine_or_fifteen T (Or.inr rfl) hQ hfree

/-- A solvable order-3840 group with neither an odd normal Sylow subgroup nor
a normal Sylow two subgroup lies in one of the three binary core families. -/
theorem order3840_mixed_core_cover (G : FiniteGrp.{0}) (hG : Nat.card G = 3840)
    (hs : Group.IsSolvable G) (hthree : ¬ HasNormalPrime 3 G) (hfive : ¬ HasNormalPrime 5 G)
    (htwo : ¬ HasNormalSylowTwo G) : ∃ b, 1 ≤ b ∧ b ≤ 3 ∧ Order3840MixedCore b G := by
  let : Group.IsSolvable G := hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 G := default
  let K := P.normalCore
  let Q := FiniteGrp.of (G ⧸ K)
  obtain ⟨b, hb8, hQ, hb3⟩ := exists_card_solvable_sylowCore_quotient_odd_nine_or_fifteen P
    (a := 8) (Or.inr rfl) hG
  have hK : Nat.card K = 2 ^ (8 - b) := by
    have hcard := K.card_mul_index
    rw [K.index_eq_card, hQ, hG] at hcard
    have hpow : 2 ^ (8 - b) * (2 ^ b * 15) = 3840 := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hb8]
      decide
    exact Nat.eq_of_mul_eq_mul_right (by positivity) (hcard.trans hpow.symm)
  have hb1 : 1 ≤ b := by
    by_contra! hb
    have hb0 : b = 0 := by omega
    have hPcard := (sylow_card_index_of_card_eq_prime_pow_mul P (a := 8) (k := 15) hG
      (by decide)).1
    have hKP : K = P.toSubgroup := Subgroup.eq_of_le_of_card_ge P.normalCore_le (by
      rw [hPcard, hK, hb0, Nat.sub_zero])
    exact htwo ⟨P, hKP ▸ inferInstanceAs K.Normal⟩
  have hQs : Group.IsSolvable (G ⧸ P.normalCore) := (isSolvable_iff_sylow_core_quotient P).mp hs
  let : Group.IsSolvable (G ⧸ P.normalCore) := hQs
  have hfree (N : Subgroup (G ⧸ P.normalCore)) (hN : N.Normal) (hp : IsPGroup 2 N) : N = ⊥ :=
    @normal_pgroup_eq_bot_sylowCore_quotient _ _ 2 _ P N hN hp
  obtain ⟨H, hHn, hH, _, _⟩ :=
    exists_normal_abelian_odd_hall_of_card_two_pow_mul_nine_or_fifteen (Or.inr rfl) hQ hfree
  exact ⟨b, hb1, hb3, FiniteGrp.of K, hK, Q, hQ, ⟨hQs, hfree⟩, hthree, hfive,
    ⟨H, hHn, hH⟩, ⟨extensionOfQuotient K (MulEquiv.refl _)⟩⟩

/-- The normal Sylow, nonsolvable, and three binary core counts give the
order-3840 allowance for the exponent-twelve comparison. -/
theorem g_order3840_le_of_sylow_counts
    (hodd : gWith (fun G => HasNormalPrime 3 G ∨ HasNormalPrime 5 G) 3840 ≤ 3616885711373312)
    (htwo : gWith HasNormalSylowTwo 3840 ≤ 11945279771775)
    (hnonsolv : gWith (fun G => ¬ Group.IsSolvable G) 3840 ≤ 60412666388152320)
    (h1 : gWith (Order3840MixedCore 1) 3840 ≤ 35634613510471680)
    (h2 : gWith (Order3840MixedCore 2) 3840 ≤ 6827345640821882880)
    (h3 : gWith (Order3840MixedCore 3) 3840 ≤ 87251401624780800) :
    g 3840 ≤ 7014273153336432767 := by
  classical
  let F : Fin 6 → FiniteGrp.{0} → Prop :=
    ![fun G => HasNormalPrime 3 G ∨ HasNormalPrime 5 G, HasNormalSylowTwo,
      fun G => ¬ Group.IsSolvable G, Order3840MixedCore 1, Order3840MixedCore 2,
      Order3840MixedCore 3]
  have hcover := Higman.gWith_le_sum_of_order_cover (P := fun _ => True) F (n := 3840) (by
    intro G hG _
    by_cases hthree : HasNormalPrime 3 G
    · exact ⟨0, Or.inl hthree⟩
    by_cases hfive : HasNormalPrime 5 G
    · exact ⟨0, Or.inr hfive⟩
    by_cases hnormal : HasNormalSylowTwo G
    · exact ⟨1, hnormal⟩
    by_cases hsolv : Group.IsSolvable G
    · obtain ⟨b, hb1, hb3, hb⟩ := order3840_mixed_core_cover G hG hsolv hthree hfive hnormal
      rcases (show b = 1 ∨ b = 2 ∨ b = 3 by omega) with rfl | rfl | rfl
      · exact ⟨3, hb⟩
      · exact ⟨4, hb⟩
      · exact ⟨5, hb⟩
    · exact ⟨2, hsolv⟩)
  have hg : g 3840 = gWith (fun _ => True) 3840 := by simp only [g, gWith, and_true]
  rw [hg]
  refine hcover.trans ?_
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change gWith (fun G => HasNormalPrime 3 G ∨ HasNormalPrime 5 G) 3840 +
    (gWith HasNormalSylowTwo 3840 + (gWith (fun G => ¬ Group.IsSolvable G) 3840 +
      (gWith (Order3840MixedCore 1) 3840 + (gWith (Order3840MixedCore 2) 3840 +
        gWith (Order3840MixedCore 3) 3840)))) ≤ 7014273153336432767
  omega

end Erdos1160

/-- info: 'Erdos1160.g_order3840_le_of_sylow_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order3840_le_of_sylow_counts
