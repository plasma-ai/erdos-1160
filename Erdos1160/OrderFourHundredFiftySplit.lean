module

public import Erdos1160.SplitActionCount
import Erdos1160.SylowCore
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.Transfer

/-!
# Split models for groups of order four hundred fifty

Transfer across the Sylow subgroup of order two gives a normal subgroup
of order two hundred twenty-five. Its characteristic Sylow five subgroup
is normal in the full group, where it has a complement of order eighteen.
-/

@[expose] public section

namespace Erdos1160

/-- Every group of order four hundred fifty has a normal subgroup of order twenty-five. -/
theorem exists_normal_twenty_five_of_card_four_hundred_fifty {G : Type*} [Group G] [Finite G]
    (hG : Nat.card G = 450) : ∃ N : Subgroup G, N.Normal ∧ Nat.card N = 25 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let Q : Sylow 2 G := Classical.choice inferInstance
  obtain ⟨hQ, hindex⟩ := sylow_card_index_of_card_eq_prime_pow_mul Q (a := 1) (k := 225)
    hG (by decide)
  have hcyc : IsCyclic Q := isCyclic_of_prime_card (by simpa only [pow_one] using hQ)
  have hmin : (Nat.card G).minFac = 2 := by rw [hG]; decide
  let hcentral := hcyc.normalizer_le_centralizer hmin
  let K := (MonoidHom.transferSylow Q hcentral).ker
  have hK : Nat.card K = 225 :=
    (MonoidHom.ker_transferSylow_isComplement' Q hcentral).index_eq_card.symm.trans hindex
  let P : Sylow 5 K := Classical.choice inferInstance
  obtain ⟨hP, hPindex⟩ :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 9) hK (by decide)
  have hd : Nat.card (Sylow 5 K) ∣ 9 := hPindex ▸ P.card_dvd_index
  have hle := Nat.le_of_dvd (by decide : 0 < 9) hd
  have hm := card_sylow_modEq_one 5 K
  change Nat.card (Sylow 5 K) % 5 = 1 at hm
  have hc : Nat.card (Sylow 5 K) = 1 ∨ Nat.card (Sylow 5 K) = 6 := by omega
  have hs := hc.resolve_right fun h => (by decide : ¬ 6 ∣ 9) (h ▸ hd)
  let : Subsingleton (Sylow 5 K) := Finite.card_le_one_iff_subsingleton.mp hs.le
  let : (P : Subgroup K).Characteristic := P.characteristic_of_subsingleton
  exact ⟨(P : Subgroup K).map K.subtype, inferInstance,
    (Subgroup.card_map_of_injective K.subtype_injective).trans hP⟩

/-- Every order-four-hundred-fifty group splits with a kernel of order twenty-five
and a complement of order eighteen. -/
theorem order_four_hundred_fifty_split (G : FiniteGrp.{0}) (hG : Nat.card G = 450) :
    ∃ N Q : FiniteGrp.{0}, Nat.card N = 25 ∧ Nat.card Q = 18 ∧ HasSplitPresentation N Q G := by
  obtain ⟨N, hnor, hN⟩ := exists_normal_twenty_five_of_card_four_hundred_fifty hG
  let : N.Normal := hnor
  have hindex : N.index = 18 := by
    have h := N.card_mul_index
    rw [hN, hG] at h
    omega
  have hcop : Nat.Coprime (Nat.card N) N.index := by rw [hN, hindex]; decide
  obtain ⟨Q, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcop
  have hQ : Nat.card Q = 18 := hcomp.symm.index_eq_card.symm.trans hindex
  have hsplit : ∃ φ : Q →* MulAut N, Nonempty (G ≃* N ⋊[φ] Q) :=
    ⟨_, ⟨(SemidirectProduct.mulEquivSubgroup hcomp).symm⟩⟩
  exact ⟨FiniteGrp.of N, FiniteGrp.of Q, hN, hQ, hsplit⟩

/--
info: 'Erdos1160.exists_normal_twenty_five_of_card_four_hundred_fifty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_normal_twenty_five_of_card_four_hundred_fifty

/--
info: 'Erdos1160.order_four_hundred_fifty_split' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms order_four_hundred_fifty_split

end Erdos1160
