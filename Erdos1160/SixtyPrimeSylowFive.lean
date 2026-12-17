module

public import Erdos1160.NormalPrime

import all Erdos1160.CumulativeTenPrimeTransfer
import all Erdos1160.OrderFourHundredThirtyTwoSylow
import Erdos1160.OrderSixty
import Erdos1160.OrderTwelve
import Erdos1160.PrimeTimesSmaller

/-!
# Groups of order sixty times a prime

For orders 1140 and 1740, a nonnormal Sylow five subgroup gives a normal
subgroup whose Sylow subgroup for the largest prime is characteristic.
-/

@[expose] public section

open CategoryTheory Equiv

namespace Erdos1160

private theorem normal_prime_of_smaller_cofactor_in_normal {G : Type*} [Group G] [Finite G]
    {p k : ℕ} (hp : p.Prime) (T : Subgroup G) [T.Normal]
    (hT : Nat.card T = p * k) (hk : k < p) :
    ∃ L : Subgroup G, L.Normal ∧ Nat.card L = p := by
  have hkpos : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    simpa [hT, hz] using (Nat.card_pos (α := T))
  have hcop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hkpos hk)
  apply normal_prime_in_normal_complement hp hkpos hcop _ T hT
  intro d hd he
  have hdlt : d.val < p := (Nat.le_of_dvd hkpos hd).trans_lt hk
  change d.val % p = 1 % p at he
  rwa [Nat.mod_eq_of_lt hdlt, Nat.mod_eq_of_lt hp.one_lt] at he

private theorem normal_five_or_normal_large_prime_of_sixty_mul {p : ℕ}
    (hp : p.Prime) (hp12 : 12 < p) (hcop : Nat.Coprime 5 (12 * p))
    (hperm : ¬ p ∣ Nat.factorial 6)
    (hcounts : ∀ d : Fin (12 * p + 1), d.val ∣ 12 * p → d.val ≡ 1 [MOD 5] →
      d.val = 1 ∨ d.val = 6 ∨ d.val = 4 * p)
    (G : FiniteGrp.{0}) (hG : Nat.card G = 5 * (12 * p)) :
    HasNormalPrime 5 G ∨ HasNormalPrime p G := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  have hP : Nat.card P = 5 ∧ P.index = 12 * p := by
    simpa only [pow_one] using sylow_card_index_of_card_eq_prime_pow_mul P
      (a := 1) (by simpa only [pow_one] using hG) (Nat.prime_five.coprime_iff_not_dvd.mp hcop)
  have hm : 0 < 12 * p := Nat.mul_pos (by decide) hp.pos
  let d := Nat.card (Sylow 5 G)
  have hd : d ∣ 12 * p := hP.2 ▸ P.card_dvd_index
  have hmod : d ≡ 1 [MOD 5] := card_sylow_modEq_one 5 G
  let N := Subgroup.normalizer (P : Set G)
  have hN : Nat.card N * d = 5 * (12 * p) := by
    have h := N.card_mul_index
    rw [← P.card_eq_index_normalizer, hG] at h
    exact h
  rcases hcounts ⟨d, Nat.lt_succ_of_le (Nat.le_of_dvd hm hd)⟩ hd hmod with h | h | h
  · let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp h.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, hP.1⟩
  · change d = 6 at h
    let f := MulAction.toPermHom G (Sylow 5 G)
    have hN' : Nat.card N = p * 10 := by rw [h] at hN; omega
    have hrange : Nat.card f.range ∣ Nat.factorial 6 := by
      have he := f.range.card_subgroup_dvd_card
      rwa [Nat.card_perm, show Nat.card (Sylow 5 G) = 6 from h] at he
    have hGdiv : p ∣ Nat.card G := by
      rw [hG, ← Nat.mul_assoc]
      exact dvd_mul_left p (5 * 12)
    have hprod := Subgroup.card_ker_mul_card_range f
    have hKdiv : p ∣ Nat.card f.ker :=
      ((hp.dvd_mul).mp (hprod.symm ▸ hGdiv)).resolve_right (fun hq => hperm (hq.trans hrange))
    obtain ⟨k, hk⟩ := hKdiv
    have hKle : Nat.card f.ker ≤ p * 10 := by
      have hle : f.ker ≤ N := sylowActionKernel_le_normalizer P
      exact hN' ▸ (Nat.le_of_dvd (Nat.card_pos (α := N)) (Subgroup.card_dvd_of_le hle))
    have hk' : k < p := by
      rw [hk] at hKle
      exact (Nat.le_of_mul_le_mul_left hKle hp.pos).trans_lt (by omega)
    exact Or.inr (normal_prime_of_smaller_cofactor_in_normal hp f.ker hk hk')
  · change d = 4 * p at h
    have hN' : Nat.card N = 15 := by
      rw [h] at hN
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by decide : 0 < 4) hp.pos)
      exact hN.trans (by omega)
    let : IsCyclic P := isCyclic_of_prime_card hP.1
    have hAut : Nat.card (MulAut P) = 4 := by
      rw [IsCyclic.card_mulAut, hP.1, Nat.totient_prime Nat.prime_five]
    have hcentral : N ≤ Subgroup.centralizer (P : Set G) := by
      intro x hx
      let y : N := ⟨x, hx⟩
      let f := (P : Subgroup G).normalizerMonoidHom
      have hD : orderOf (f y) ∣ 15 :=
        hN' ▸ (orderOf_map_dvd f y).trans (orderOf_dvd_natCard y)
      have hA : orderOf (f y) ∣ 4 := hAut ▸ orderOf_dvd_natCard (f y)
      have hf : f y = 1 := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (by decide) hD hA)
      have hy : y ∈ f.ker := MonoidHom.mem_ker.mpr hf
      rwa [Subgroup.normalizerMonoidHom_ker] at hy
    let T := (MonoidHom.transferSylow P hcentral).ker
    have hcomp := MonoidHom.ker_transferSylow_isComplement' P hcentral
    have hT : Nat.card T = p * 12 :=
      (hcomp.index_eq_card.symm.trans hP.2).trans (Nat.mul_comm 12 p)
    exact Or.inr (normal_prime_of_smaller_cofactor_in_normal hp T hT hp12)

private theorem g_sixty_mul_prime_le {p : ℕ} (hp : p.Prime) (hp12 : 12 < p)
    (hcop : Nat.Coprime 5 (12 * p)) (hcop60 : p.Coprime 60)
    (hperm : ¬ p ∣ Nat.factorial 6)
    (hcounts : ∀ d : Fin (12 * p + 1), d.val ∣ 12 * p → d.val ≡ 1 [MOD 5] →
      d.val = 1 ∨ d.val = 6 ∨ d.val = 4 * p) :
    g (5 * (12 * p)) ≤ (12 * p) * 84 + 1740 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact p.Prime := ⟨hp⟩
  let n := 5 * (12 * p)
  let A := classesWith (HasNormalPrime 5) n
  let B := classesWith (HasNormalPrime p) n
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = n} ⊆ A ∪ B := by
    rintro _ ⟨G, hG, rfl⟩
    rcases normal_five_or_normal_large_prime_of_sixty_mul hp hp12 hcop hperm hcounts G hG with h | h
    · exact Or.inl ⟨G, ⟨hG, h⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, h⟩, rfl⟩
  have hm : g (12 * p) ≤ 84 := by
    rw [Nat.mul_comm]
    exact (g_prime_mul_le_of_lt hp (by decide) hp12).trans (Nat.mul_le_mul_left 12 g_twelve_le_seven)
  have hA : A.ncard ≤ (12 * p) * 84 :=
    (normal_prime_classes_le 5 (12 * p) hcop).trans (Nat.mul_le_mul_left _ hm)
  have hB : B.ncard ≤ 1740 := by
    change gWith (HasNormalPrime p) n ≤ _
    rw [show n = p * 60 by dsimp [n]; omega]
    exact (normal_prime_classes_le p 60 hcop60).trans (Nat.mul_le_mul_left 60 g_sixty_le_twenty_nine)
  calc
    _ ≤ (A ∪ B).ncard := Set.ncard_le_ncard hcover
      ((classesWith_finite _ _).union (classesWith_finite _ _))
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add hA hB

/-- There are at most 20,892 isomorphism classes of order 1140. -/
theorem g_order1140_le : g 1140 ≤ 20892 :=
  g_sixty_mul_prime_le (p := 19) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

/-- There are at most 30,972 isomorphism classes of order 1740. -/
theorem g_order1740_le : g 1740 ≤ 30972 :=
  g_sixty_mul_prime_le (p := 29) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

end Erdos1160

/-- info: 'Erdos1160.g_order1140_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order1140_le

/-- info: 'Erdos1160.g_order1740_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.g_order1740_le
