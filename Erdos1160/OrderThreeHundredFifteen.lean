module

public import Erdos1160.PrimeCofactor
import Erdos1160.PrimeSquareAndFifteen
import Mathlib.GroupTheory.Transfer

/-!
# Groups of order three hundred fifteen

The Sylow five normalizer centralizes its Sylow subgroup because the
automorphism group has order four. Transfer gives a normal complement
of order sixty-three. Its characteristic Sylow seven subgroup is
therefore normal in the full group.
-/

@[expose] public section

namespace Erdos1160

private theorem unique_sylow_seven_count_index_nine (d : ℕ)
    (hd : d ∣ 9) (hm : d ≡ 1 [MOD 7]) : d = 1 := by
  have hle := Nat.le_of_dvd (by decide : 0 < 9) hd
  change d % 7 = 1 % 7 at hm
  have h : d = 1 ∨ d = 8 := by omega
  rcases h with rfl | rfl
  · rfl
  · exact ((by decide : ¬ 8 ∣ 9) hd).elim

/-- Every group of order 315 has a normal subgroup of order seven. -/
theorem exists_normal_seven_of_card_three_hundred_fifteen {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 315) : ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 7 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let Q : Sylow 5 G := default
  obtain ⟨hQ, hindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 63)
    hG (by decide)
  let : IsCyclic Q := isCyclic_of_prime_card (by simpa only [pow_one] using hQ)
  let f := (Q : Subgroup G).normalizerMonoidHom
  have hAut : Nat.card (MulAut Q) = 4 := by rw [IsCyclic.card_mulAut, hQ]; decide
  have hdAut : Nat.card f.range ∣ 4 := hAut ▸ f.range.card_subgroup_dvd_card
  have hdN : Nat.card f.range ∣ Nat.card (Subgroup.normalizer (Q : Set G)) := by
    calc
      _ ∣ Nat.card f.ker * Nat.card f.range := dvd_mul_left _ _
      _ = _ := Subgroup.card_ker_mul_card_range f
  have hdG : Nat.card f.range ∣ 315 := hG ▸ hdN.trans (Subgroup.card_subgroup_dvd_card _)
  have hrange : f.range = ⊥ := f.range.eq_bot_of_card_eq
    (Nat.dvd_one.mp (show Nat.card f.range ∣ 1 from Nat.dvd_gcd hdG hdAut))
  have hcentral : Subgroup.normalizer (Q : Set G) ≤ Subgroup.centralizer (Q : Set G) := by
    intro x hx
    have hr : f ⟨x, hx⟩ ∈ f.range := ⟨⟨x, hx⟩, rfl⟩
    rw [hrange, Subgroup.mem_bot] at hr
    have hk : (⟨x, hx⟩ : Subgroup.normalizer (Q : Set G)) ∈
        (Q : Subgroup G).normalizerMonoidHom.ker := MonoidHom.mem_ker.mpr hr
    rwa [Subgroup.normalizerMonoidHom_ker] at hk
  let K := (MonoidHom.transferSylow Q hcentral).ker
  have hK : Nat.card K = 63 :=
    (MonoidHom.ker_transferSylow_isComplement' Q hcentral).index_eq_card.symm.trans hindex
  obtain ⟨P, hPnormal, hP⟩ := exists_normal_prime_of_unique_sylow_count Nat.prime_seven
    (by decide : Nat.Coprime 7 9) unique_sylow_seven_count_index_nine hK
  let S : Sylow 7 K := Sylow.ofCard P (by rw [hP, hK]; decide +kernel)
  let : P.Characteristic := S.characteristic_of_normal hPnormal
  refine ⟨P.map K.subtype, inferInstance, ?_⟩
  exact (Nat.card_congr (P.equivMapOfInjective K.subtype Subtype.val_injective).toEquiv).symm.trans hP

private theorem g_forty_five_le : g 45 ≤ 18 := by
  have h := g_prime_mul_le_of_unique_sylow_count Nat.prime_five
    (by decide : Nat.Coprime 5 9) (fun d hd hm => by
      have hle := Nat.le_of_dvd (by decide : 0 < 9) hd
      change d % 5 = 1 % 5 at hm
      have ht : d = 1 ∨ d = 6 := by omega
      rcases ht with rfl | rfl
      · rfl
      · exact ((by decide : ¬ 6 ∣ 9) hd).elim)
  simpa only [g_nine, Nat.reduceMul] using h

/-- At most 810 isomorphism classes have order 315. -/
theorem g_three_hundred_fifteen_le : g 315 ≤ 810 := by
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  have horders : {G : FiniteGrp.{0} | Nat.card G = 315} =
      {G : FiniteGrp.{0} | Nat.card G = 315 ∧ HasNormalPrime 7 G} := by
    ext G
    exact ⟨fun h => ⟨h, exists_normal_seven_of_card_three_hundred_fifteen h⟩, And.left⟩
  calc
    g 315 = gWith (HasNormalPrime 7) 315 := by
      unfold g gWith
      rw [horders]
    _ ≤ 45 * g 45 := normal_prime_classes_le 7 45 (by decide)
    _ ≤ 810 := Nat.mul_le_mul_left 45 g_forty_five_le

/-- info: 'Erdos1160.g_three_hundred_fifteen_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_three_hundred_fifteen_le

end Erdos1160
