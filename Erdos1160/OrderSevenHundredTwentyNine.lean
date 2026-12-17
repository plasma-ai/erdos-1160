module

public import Erdos1160.OrderTwoHundredFortyThree
public import Erdos1160.PrimeIndexExtensionCount
public import Erdos1160.PrimePowerSylowAutBound
import Erdos1160.OrderTwoHundredFortyThreeAbelianModels
import Erdos1160.RestrictedKernelCount
import Mathlib.GroupTheory.Nilpotent

/-!
# An upper bound for groups of order 729

A normal subgroup of index three has order 243. In the nonabelian kernel case
its center has order at most 27. Lifts can use one action from each coset of
the inner automorphisms, and each action allows at most 27 lift powers.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private abbrev C3 := Multiplicative (ZMod 3)

private theorem card_c3 : Nat.card C3 = 3 := by
  rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

private theorem exists_normal_kernel_order729 (G : FiniteGrp.{0})
    (hG : Nat.card G = 729) : ExtensionOfKernelOrder 243 C3 G := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hGp : IsPGroup 3 G := IsPGroup.of_card (show Nat.card G = 3 ^ 6 from hG)
  let : Group.IsNilpotent G := hGp.isNilpotent
  have hdvd : 3 ∣ Nat.card G := hG.symm ▸ (by decide : 3 ∣ 729)
  obtain ⟨K, hi, hK⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card hdvd
  let : K.Normal := hK
  have hk := K.card_mul_index
  rw [hi, hG] at hk
  have hk' : Nat.card K = 243 := by omega
  have hq : Nat.card (G ⧸ K) = 3 := K.index_eq_card ▸ hi
  let e : (G ⧸ K) ≃* C3 := mulEquivOfPrimeCardEq hq card_c3
  exact hk' ▸ extensionOfKernelOrder_of_quotient K e

/-- There are at most 2,951,623,314 isomorphism classes of groups of order 729. -/
theorem g_seven_hundred_twenty_nine_le_inner_actions : g 729 ≤ 2951623314 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P (N G : FiniteGrp.{0}) := Nonempty (GroupExtension N G C3)
  let A (G : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 243 ∧ IsAbelian N ∧ P N G
  let B (G : FiniteGrp.{0}) := ∃ N : FiniteGrp.{0}, Nat.card N = 243 ∧ ¬ IsAbelian N ∧ P N G
  have htransport (N N' E : FiniteGrp.{0}) (e : N' ≃* N) (h : P N E) : P N' E :=
    ⟨changeKernel e h.some⟩
  have hfixed (N : FiniteGrp.{0}) (hN : Nat.card N = 243) :
      gWith (P N) 729 ≤ 3 ^ 10 * Nat.card (Subgroup.center N) := by
    let R : Sylow 3 (MulAut N) := default
    have ha := card_sylow_mulAut_prime_pow_le_choose_two (p := 3) (r := 5) hN R
    have h := gWith_prime_index_extension_le N C3 (r := 5) hN card_c3 R
    rw [hN] at h
    exact h.trans (Nat.mul_le_mul_right _ ha)
  have hA : gWith A 729 ≤ 7 * 3 ^ 15 := by
    have ha := gWith_by_restricted_kernel_le IsAbelian P 243 729 (3 ^ 15) htransport
      (fun N hN _ => (hfixed N hN).trans (by
        have hZ := Nat.card_le_card_of_injective (Subgroup.center N).subtype Subtype.val_injective
        rw [hN] at hZ
        exact (Nat.mul_le_mul_left (3 ^ 10) hZ).trans (by decide)))
    exact ha.trans (Nat.mul_le_mul_right _ gWith_abelian_order_two_hundred_forty_three_le)
  have hB : gWith B 729 ≤ 16095 * 3 ^ 11 := by
    have hn := gWith_by_restricted_kernel_le (fun N => ¬ IsAbelian N) P 243 729 (3 ^ 11)
      htransport (fun N hN hn => by
        let R : Sylow 3 (MulAut N) := default
        have ha := card_sylow_mulAut_prime_pow_le_choose_two (p := 3) (r := 5) hN R
        have h := gWith_prime_index_extension_mul_card_le N C3 (r := 5) hN card_c3 R
        rw [hN] at h
        have hZ := card_center_le_twenty_seven_of_nonabelian_order243 hN
          (fun hc => hn hc.is_comm.comm)
        refine Nat.le_of_mul_le_mul_right (c := 243) ?_ (by decide)
        exact h.trans ((Nat.mul_le_mul ha (Nat.pow_le_pow_left hZ 2)).trans (by decide)))
    have hnon : gWith (fun N => ¬ IsAbelian N) 243 ≤ g 243 := by
      exact Set.ncard_le_ncard (Set.image_mono (fun _ hn => hn.1)) (classes_finite 243)
    exact hn.trans (Nat.mul_le_mul_right _ (hnon.trans g_order243_le))
  have hcover : (cls '' {G : FiniteGrp.{0} | Nat.card G = 729}) ⊆
      classesWith A 729 ∪ classesWith B 729 := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨N, hN, hP⟩ := exists_normal_kernel_order729 G hG
    by_cases ha : IsAbelian N
    · exact Or.inl ⟨G, ⟨hG, N, hN, ha, hP⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, N, hN, ha, hP⟩, rfl⟩
  calc
    g 729 ≤ (classesWith A 729 ∪ classesWith B 729).ncard :=
      Set.ncard_le_ncard hcover ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ gWith A 729 + gWith B 729 := Set.ncard_union_le _ _
    _ ≤ 2951623314 := (Nat.add_le_add hA hB).trans (by decide)

/-- The earlier allowance for groups of order 729. -/
theorem g_seven_hundred_twenty_nine_le : g 729 ≤ 25761071034 :=
  g_seven_hundred_twenty_nine_le_inner_actions.trans (by decide)

end Erdos1160

/--
info: 'Erdos1160.g_seven_hundred_twenty_nine_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_seven_hundred_twenty_nine_le

/-- info: 'Erdos1160.g_seven_hundred_twenty_nine_le_inner_actions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_seven_hundred_twenty_nine_le_inner_actions
