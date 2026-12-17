module

public import Erdos1160.Order6561LargeCenter
public import Erdos1160.Order2187Count
import Erdos1160.PrimeIndexExtensionCount
import Erdos1160.PrimePowerSylowAutBound
import Mathlib.GroupTheory.Nilpotent

public section

open Subgroup

namespace Erdos1160.Order6561

private abbrev C3 := Multiplicative (ZMod 3)

private theorem card_c3 : Nat.card C3 = 3 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private theorem exists_kernel (G : FiniteGrp.{0}) (hG : Nat.card G = 6561) :
    ExtensionOfKernelOrder 2187 C3 G := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hGp : IsPGroup 3 G := IsPGroup.of_card (show Nat.card G = 3 ^ 8 from hG)
  let : Group.IsNilpotent G := hGp.isNilpotent
  have hdvd : 3 ∣ Nat.card G := hG.symm ▸ (by decide : 3 ∣ 6561)
  obtain ⟨K, hi, hK⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card hdvd
  let : K.Normal := hK
  have hk := K.card_mul_index
  rw [hi, hG] at hk
  have hk' : Nat.card K = 2187 := by omega
  have hq : Nat.card (G ⧸ K) = 3 := K.index_eq_card ▸ hi
  let e : (G ⧸ K) ≃* C3 := mulEquivOfPrimeCardEq hq card_c3
  exact hk' ▸ extensionOfKernelOrder_of_quotient K e

/-- Splitting index-three kernels by the order of their centers bounds the
number of isomorphism classes at order 6561. -/
theorem order6561_count_le : g 6561 ≤ 1833032861906530276660035780 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P (N G : FiniteGrp.{0}) := Nonempty (GroupExtension N G C3)
  let A (G : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 2187 ∧
    Nat.card (center N) ≤ 27 ∧ P N G
  let B (G : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 2187 ∧
    27 < Nat.card (center N) ∧ P N G
  have htransport (N N' E : FiniteGrp.{0}) (e : N' ≃* N) (h : P N E) : P N' E :=
    ⟨changeKernel e h.some⟩
  have hA : gWith A 6561 ≤ 386732176451115705 * 3 ^ 20 := by
    have h := gWith_by_restricted_kernel_le (fun N => Nat.card (center N) ≤ 27) P 2187 6561
      (3 ^ 20) htransport (by
        intro N hN hz
        let R : Sylow 3 (MulAut N) := default
        have ha := card_sylow_mulAut_prime_pow_le_choose_two (p := 3) (r := 7) hN R
        have ht := gWith_prime_index_extension_mul_card_le N C3 (r := 7) hN card_c3 R
        rw [hN] at ht
        refine Nat.le_of_mul_le_mul_right (c := 2187) ?_ (by decide)
        exact ht.trans ((Nat.mul_le_mul ha (Nat.pow_le_pow_left hz 2)).trans (by decide)))
    have ha : gWith (fun N => Nat.card (center N) ≤ 27) 2187 ≤ g 2187 :=
      Set.ncard_le_ncard (Set.image_mono fun _ h => h.1) (classes_finite _)
    exact h.trans (Nat.mul_le_mul_right _ (ha.trans g_order2187_le))
  have hB : gWith B 6561 ≤ (15 * (5 * 81 ^ 6)) * 3 ^ 28 := by
    have h := gWith_by_restricted_kernel_le (fun N => 27 < Nat.card (center N)) P 2187 6561
      (3 ^ 28) htransport (by
        intro N hN _
        let R : Sylow 3 (MulAut N) := default
        have ha := card_sylow_mulAut_prime_pow_le_choose_two (p := 3) (r := 7) hN R
        have ht := gWith_prime_index_extension_le N C3 (r := 7) hN card_c3 R
        have hz := Nat.card_le_card_of_injective (center N).subtype Subtype.val_injective
        rw [hN] at ht hz
        exact ht.trans ((Nat.mul_le_mul ha hz).trans (by decide)))
    exact h.trans (Nat.mul_le_mul_right _ large_center_classes_le)
  have hcover : (cls '' {G : FiniteGrp.{0} | Nat.card G = 6561}) ⊆
      classesWith A 6561 ∪ classesWith B 6561 := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨N, hN, hP⟩ := exists_kernel G hG
    by_cases hZ : Nat.card (center N) ≤ 27
    · exact Or.inl ⟨G, ⟨hG, N, hN, hZ, hP⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, N, hN, lt_of_not_ge hZ, hP⟩, rfl⟩
  calc
    g 6561 ≤ (classesWith A 6561 ∪ classesWith B 6561).ncard :=
      Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ gWith A 6561 + gWith B 6561 := Set.ncard_union_le _ _
    _ ≤ _ := (Nat.add_le_add hA hB).trans (by decide)

end Erdos1160.Order6561
