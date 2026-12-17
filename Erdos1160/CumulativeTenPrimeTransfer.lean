module

public import Erdos1160.PrimeCofactor
import Erdos1160.OrderFiftySix
import Erdos1160.OrderEight
import Erdos1160.OrderTwentySeven
import Erdos1160.OrderOneFortySevenSharp
import Erdos1160.OrderOneHundredThirtyTwo
import Erdos1160.OrderSeventyFive
import Erdos1160.OrderTwelve
import Erdos1160.PrimeTimesSmaller
import Mathlib.GroupTheory.Transfer

/-!
# Upper-half counts via a characteristic prime subgroup

A prime-order Sylow subgroup is normal or has a normal complement by
transfer. A unique Sylow subgroup of prime order in that complement
is characteristic, and hence normal in the original group.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private theorem normal_prime_or_normal_complement_of_sylow_count {G : Type*}
    [Group G] [Finite G] {p m : ℕ} (hp : p.Prime) (hm : 0 < m) (hcop : p.Coprime m)
    (hctrl : ∀ d : Fin (m + 1), d.val ∣ m → d.val ≡ 1 [MOD p] →
      d.val = 1 ∨ (p * (m / d.val)).Coprime (p - 1))
    (hG : Nat.card G = p * m) :
    (∃ N : Subgroup G, N.Normal ∧ Nat.card N = p) ∨
      ∃ N : Subgroup G, N.Normal ∧ Nat.card N = m := by
  let : Fact p.Prime := ⟨hp⟩
  let P : Sylow p G := default
  have hP : Nat.card P = p ∧ P.index = m := by
    simpa only [pow_one] using sylow_card_index_of_card_eq_prime_pow_mul P
      (a := 1) (by simpa only [pow_one] using hG) (hp.coprime_iff_not_dvd.mp hcop)
  let d := Nat.card (Sylow p G)
  have hd : d ∣ m := hP.2 ▸ P.card_dvd_index
  rcases hctrl ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd hm hd)⟩ hd
    (card_sylow_modEq_one p G) with hs | hc
  · let : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp hs.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, hP.1⟩
  let H := Subgroup.normalizer (P : Set G)
  have hH : Nat.card H = p * (m / d) := by
    have h := H.card_mul_index
    rw [← P.card_eq_index_normalizer, hG] at h
    apply Nat.eq_of_mul_eq_mul_right (show 0 < d from Nat.card_pos)
    rw [h, mul_assoc, Nat.div_mul_cancel hd]
  let : IsCyclic P := isCyclic_of_prime_card hP.1
  have hA : Nat.card (MulAut P) = p - 1 := by
    rw [IsCyclic.card_mulAut, hP.1, Nat.totient_prime hp]
  have hcentral : H ≤ Subgroup.centralizer (P : Set G) := by
    intro x hx
    let y : H := ⟨x, hx⟩
    let f := (P : Subgroup G).normalizerMonoidHom
    have hN : orderOf (f y) ∣ p * (m / d) :=
      hH ▸ (orderOf_map_dvd f y).trans (orderOf_dvd_natCard y)
    have hAut : orderOf (f y) ∣ p - 1 := hA ▸ orderOf_dvd_natCard (f y)
    have hf : f y = 1 :=
      orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc hN hAut)
    have hy : y ∈ (P : Subgroup G).normalizerMonoidHom.ker := MonoidHom.mem_ker.mpr hf
    rwa [Subgroup.normalizerMonoidHom_ker] at hy
  let T := (MonoidHom.transferSylow P hcentral).ker
  have hT := MonoidHom.ker_transferSylow_isComplement' P hcentral
  exact Or.inr ⟨T, inferInstance, hT.index_eq_card.symm.trans hP.2⟩

private theorem normal_prime_in_normal_complement {G : Type*} [Group G] [Finite G]
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (hcop : q.Coprime k)
    (hcount : ∀ d : Fin (k + 1), d.val ∣ k → d.val ≡ 1 [MOD q] → d.val = 1)
    (T : Subgroup G) [T.Normal] (hT : Nat.card T = q * k) :
    ∃ L : Subgroup G, L.Normal ∧ Nat.card L = q := by
  let : Fact q.Prime := ⟨hq⟩
  let Q : Sylow q T := default
  have hQ : Nat.card Q = q ∧ Q.index = k := by
    simpa only [pow_one] using sylow_card_index_of_card_eq_prime_pow_mul Q
      (a := 1) (by simpa only [pow_one] using hT) (hq.coprime_iff_not_dvd.mp hcop)
  have hd : Nat.card (Sylow q T) ∣ k := hQ.2 ▸ Q.card_dvd_index
  have hs := hcount ⟨Nat.card (Sylow q T), Nat.lt_succ_of_le (Nat.le_of_dvd hk hd)⟩ hd
    (card_sylow_modEq_one q T)
  let : Subsingleton (Sylow q T) := Finite.card_le_one_iff_subsingleton.mp hs.le
  exact ⟨(Q : Subgroup T).map T.subtype, inferInstance,
    (Subgroup.card_map_of_injective T.subtype_injective).trans hQ.1⟩

private theorem g_le_of_prime_transfer {p q m k t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hk : 0 < k) (hcopP : p.Coprime (q * k))
    (hcopQ : q.Coprime k) (hcopT : q.Coprime t) (hm : m = q * k) (ht : p * m = q * t)
    (hctrl : ∀ d : Fin (m + 1), d.val ∣ m → d.val ≡ 1 [MOD p] →
      d.val = 1 ∨ (p * (m / d.val)).Coprime (p - 1))
    (hcount : ∀ d : Fin (k + 1), d.val ∣ k → d.val ≡ 1 [MOD q] → d.val = 1) :
    g (p * m) ≤ m * g m + t * g t := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  let A := classesWith (HasNormalPrime p) (p * m)
  let B := classesWith (HasNormalPrime q) (p * m)
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = p * m} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    rcases normal_prime_or_normal_complement_of_sylow_count hp
      (hm.symm ▸ Nat.mul_pos hq.pos hk) (hm.symm ▸ hcopP) hctrl hG with h | ⟨T, hn, hT⟩
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · let : T.Normal := hn
      exact Or.inr ⟨G, ⟨hG, normal_prime_in_normal_complement hq hk hcopQ hcount T
        (hT.trans hm)⟩, rfl⟩
  have hA : A.ncard ≤ m * g m := normal_prime_classes_le p m (hm.symm ▸ hcopP)
  have hB : B.ncard ≤ t * g t := by
    change gWith (HasNormalPrime q) (p * m) ≤ t * g t
    rw [ht]
    exact normal_prime_classes_le q t hcopT
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add hA hB

private theorem g_bound_of_prime_cofactor {p m C : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hcop : p.Coprime m)
    (hcount : ∀ d : Fin (m + 1), d.val ∣ m → d.val ≡ 1 [MOD p] → d.val = 1)
    (hcap : g m ≤ C) : g (p * m) ≤ m * C :=
  (g_prime_mul_le_of_unique_sylow_count hp hcop fun d hd hc =>
    hcount ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd hm hd)⟩ hd hc).trans
      (Nat.mul_le_mul_left _ hcap)

private theorem g_one_hundred_four_le_forty : g 104 ≤ 40 :=
  (g_prime_mul_le_of_lt (p := 13) (m := 8) (by decide) (by decide) (by decide)).trans
    (Nat.mul_le_mul_left 8 g_eight_le_five)

/-- There are at most 5760 isomorphism classes at order 520. -/
theorem g_five_hundred_twenty_le : g 520 ≤ 5760 :=
  (g_le_of_prime_transfer (p := 13) (q := 5) (m := 40) (k := 8) (t := 104)
    (by decide) Nat.prime_five (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)).trans
    (Nat.add_le_add (Nat.mul_le_mul_left 40 (g_forty_le.trans (Nat.mul_le_mul_left 8 g_eight_le_five)))
      (Nat.mul_le_mul_left 104 g_one_hundred_four_le_forty))

/-- There are at most 44825 isomorphism classes at order 525. -/
theorem g_five_hundred_twenty_five_le : g 525 ≤ 44825 := by
  have h175 : g 175 ≤ 50 := g_bound_of_prime_cofactor (p := 7) (m := 25) (C := 2)
    Nat.prime_seven (by decide) (by decide) (by decide +kernel) (g_prime_sq Nat.prime_five).le
  exact (g_le_of_prime_transfer (p := 3) (q := 7) (m := 175) (k := 25) (t := 75)
    Nat.prime_three Nat.prime_seven (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)).trans
    (Nat.add_le_add (Nat.mul_le_mul_left 175 h175)
      (Nat.mul_le_mul_left 75 g_seventy_five_le_four_hundred_eighty_one))

/-- There are at most 6960 isomorphism classes at order 728. -/
theorem g_seven_hundred_twenty_eight_le : g 728 ≤ 6960 :=
  (g_le_of_prime_transfer (p := 7) (q := 13) (m := 104) (k := 8) (t := 56)
    Nat.prime_seven (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)).trans
    (Nat.add_le_add (Nat.mul_le_mul_left 104 g_one_hundred_four_le_forty)
      (Nat.mul_le_mul_left 56 g_fifty_six_le_fifty))

/-- There are at most 25480 isomorphism classes at order 735. -/
theorem g_seven_hundred_thirty_five_le : g 735 ≤ 25480 := by
  have h245 : g 245 ≤ 98 := g_bound_of_prime_cofactor (p := 5) (m := 49) (C := 2)
    Nat.prime_five (by decide) (by decide) (by decide +kernel) (g_prime_sq Nat.prime_seven).le
  exact (g_le_of_prime_transfer (p := 3) (q := 5) (m := 245) (k := 49) (t := 147)
    Nat.prime_three Nat.prime_five (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)).trans
    (Nat.add_le_add (Nat.mul_le_mul_left 245 h245)
      (Nat.mul_le_mul_left 147 g_one_hundred_forty_seven_le_ten))

/-- There are at most 19992 isomorphism classes at order 924. -/
theorem g_nine_hundred_twenty_four_le : g 924 ≤ 19992 := by
  have h84 : g 84 ≤ 84 := g_bound_of_prime_cofactor (p := 7) (m := 12) (C := 7)
    Nat.prime_seven (by decide) (by decide) (by decide +kernel) g_twelve_le_seven
  exact (g_le_of_prime_transfer (p := 11) (q := 7) (m := 84) (k := 12) (t := 132)
    (by decide) Nat.prime_seven (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)).trans
    (Nat.add_le_add (Nat.mul_le_mul_left 84 h84)
      (Nat.mul_le_mul_left 132 g_one_hundred_thirty_two_le))

/-- There are at most 43740 isomorphism classes at order 945. -/
theorem g_nine_hundred_forty_five_le : g 945 ≤ 43740 := by
  have h189 : g 189 ≤ 135 := g_bound_of_prime_cofactor (p := 7) (m := 27) (C := 5)
    Nat.prime_seven (by decide) (by decide) (by decide +kernel) g_twenty_seven.le
  have h135 : g 135 ≤ 135 := g_bound_of_prime_cofactor (p := 5) (m := 27) (C := 5)
    Nat.prime_five (by decide) (by decide) (by decide +kernel) g_twenty_seven.le
  exact (g_le_of_prime_transfer (p := 5) (q := 7) (m := 189) (k := 27) (t := 135)
    Nat.prime_five Nat.prime_seven (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)).trans
    (Nat.add_le_add (Nat.mul_le_mul_left 189 h189) (Nat.mul_le_mul_left 135 h135))

end Erdos1160

/-- info: 'Erdos1160.g_five_hundred_twenty_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_five_hundred_twenty_le

/-- info: 'Erdos1160.g_five_hundred_twenty_five_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_five_hundred_twenty_five_le

/-- info: 'Erdos1160.g_seven_hundred_twenty_eight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_seven_hundred_twenty_eight_le

/-- info: 'Erdos1160.g_seven_hundred_thirty_five_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_seven_hundred_thirty_five_le

/-- info: 'Erdos1160.g_nine_hundred_twenty_four_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_nine_hundred_twenty_four_le

/-- info: 'Erdos1160.g_nine_hundred_forty_five_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_nine_hundred_forty_five_le
