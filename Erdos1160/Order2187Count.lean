module

public import Erdos1160.OrderSevenHundredTwentyNine
import Erdos1160.AbelianProductCount
import Erdos1160.RestrictedKernelCount
import Mathlib.GroupTheory.Nilpotent

/-!
# Groups of order 2187

A normal subgroup of index three has order 729. For a nonabelian kernel,
its center has order at most 81. Counting actions modulo inner automorphisms
bounds the extensions of each such kernel by `3 ^ 17`.
-/

public section

open CategoryTheory

namespace Erdos1160

private abbrev C3 := Multiplicative (ZMod 3)

private theorem card_c3 : Nat.card C3 = 3 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private theorem card_center_le_of_nonabelian_order729 {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 729) (hnc : ¬ IsMulCommutative G) : Nat.card (Subgroup.center G) ≤ 81 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k, _, hk⟩ := IsPGroup.card_center_eq_prime_pow
    (p := 3) (n := 6) hG (by decide)
  have hk4 : k ≤ 4 := by
    by_contra! h
    have hcyclic : IsCyclic (G ⧸ Subgroup.center G) := by
      apply isCyclic_of_card_dvd_prime (p := 3)
      rw [← mul_dvd_mul_iff_left (show (243 : ℕ) ≠ 0 by decide),
        show (243 : ℕ) * 3 = 729 by decide, ← hG, ← (Subgroup.center G).card_mul_index]
      apply mul_dvd_mul_right
      rw [hk]
      exact Nat.pow_dvd_pow 3 (show 5 ≤ k by omega)
    exact hnc (isMulCommutative_of_isCyclic_quotient_center_self G)
  rw [hk]
  exact Nat.pow_le_pow_right (by decide) hk4

private theorem exists_normal_kernel_order2187 (G : FiniteGrp.{0})
    (hG : Nat.card G = 2187) : ExtensionOfKernelOrder 729 C3 G := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hGp : IsPGroup 3 G := IsPGroup.of_card (show Nat.card G = 3 ^ 7 from hG)
  let : Group.IsNilpotent G := hGp.isNilpotent
  have hdvd : 3 ∣ Nat.card G := hG.symm ▸ (by decide : 3 ∣ 2187)
  obtain ⟨K, hi, hK⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card hdvd
  let : K.Normal := hK
  have hk := K.card_mul_index
  rw [hi, hG] at hk
  have hk' : Nat.card K = 729 := by omega
  have hq : Nat.card (G ⧸ K) = 3 := K.index_eq_card ▸ hi
  let e : (G ⧸ K) ≃* C3 := mulEquivOfPrimeCardEq hq card_c3
  exact hk' ▸ extensionOfKernelOrder_of_quotient K e

/-- Bound the groups of order 2187 by abelian and nonabelian kernels of index three. -/
theorem g_order2187_le : g 2187 ≤ 386732176451115705 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P (N G : FiniteGrp.{0}) := Nonempty (GroupExtension N G C3)
  let A (G : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 729 ∧ IsAbelian N ∧ P N G
  let B (G : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 729 ∧ ¬ IsAbelian N ∧ P N G
  have htransport (N N' E : FiniteGrp.{0}) (e : N' ≃* N) (h : P N E) : P N' E :=
    ⟨changeKernel e h.some⟩
  have hfixed (N : FiniteGrp.{0}) (hN : Nat.card N = 729) :
      gWith (P N) 2187 ≤ 3 ^ 15 * Nat.card (Subgroup.center N) := by
    let R : Sylow 3 (MulAut N) := default
    have ha := card_sylow_mulAut_prime_pow_le_choose_two (p := 3) (r := 6) hN R
    have h := gWith_prime_index_extension_le N C3 (r := 6) hN card_c3 R
    rw [hN] at h
    exact h.trans (Nat.mul_le_mul_right _ ha)
  have hA : gWith A 2187 ≤ 729 ^ 2 * 3 ^ 21 := by
    have ha := gWith_by_restricted_kernel_le IsAbelian P 729 2187 (3 ^ 21) htransport
      (fun N hN _ => (hfixed N hN).trans (by
        have hZ := Nat.card_le_card_of_injective (Subgroup.center N).subtype Subtype.val_injective
        rw [hN] at hZ
        exact (Nat.mul_le_mul_left (3 ^ 15) hZ).trans (by decide)))
    exact ha.trans (Nat.mul_le_mul_right _ (gWith_abelian_le_sq 729))
  have hB : gWith B 2187 ≤ 2951623314 * 3 ^ 17 := by
    have hn := gWith_by_restricted_kernel_le (fun N => ¬ IsAbelian N) P 729 2187 (3 ^ 17)
      htransport (fun N hN hn => by
        let R : Sylow 3 (MulAut N) := default
        have ha := card_sylow_mulAut_prime_pow_le_choose_two (p := 3) (r := 6) hN R
        have h := gWith_prime_index_extension_mul_card_le N C3 (r := 6) hN card_c3 R
        rw [hN] at h
        have hZ := card_center_le_of_nonabelian_order729 hN
          (fun hc => hn hc.is_comm.comm)
        refine Nat.le_of_mul_le_mul_right (c := 729) ?_ (by decide)
        exact h.trans ((Nat.mul_le_mul ha (Nat.pow_le_pow_left hZ 2)).trans (by decide)))
    have hnon : gWith (fun N => ¬ IsAbelian N) 729 ≤ g 729 := by
      exact Set.ncard_le_ncard (Set.image_mono (fun _ hn => hn.1)) (classes_finite 729)
    exact hn.trans (Nat.mul_le_mul_right _ (hnon.trans g_seven_hundred_twenty_nine_le_inner_actions))
  have hcover : (cls '' {G : FiniteGrp.{0} | Nat.card G = 2187}) ⊆
      classesWith A 2187 ∪ classesWith B 2187 := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨N, hN, hP⟩ := exists_normal_kernel_order2187 G hG
    by_cases ha : IsAbelian N
    · exact Or.inl ⟨G, ⟨hG, N, hN, ha, hP⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, N, hN, ha, hP⟩, rfl⟩
  calc
    g 2187 ≤ (classesWith A 2187 ∪ classesWith B 2187).ncard :=
      Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ gWith A 2187 + gWith B 2187 := Set.ncard_union_le _ _
    _ ≤ 386732176451115705 := (Nat.add_le_add hA hB).trans (by decide)

end Erdos1160

/-- info: 'Erdos1160.g_order2187_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order2187_le
