module

public import Erdos1160.NormalPrime
public import Erdos1160.PrimeSylowElements

import Erdos1160.FourSylowThree
import Erdos1160.OrderTwoHundredSixtyFourCore
import Erdos1160.PrimeCofactor
import Mathlib.GroupTheory.Transfer

/-!
# Sylow subgroups of groups of order 1716

The action on twelve Sylow eleven subgroups gives a normal subgroup of
order thirteen. In the two large Sylow-count cases, transfer gives a
normal prime subgroup unless both prime centralizers are minimal.
-/

@[expose] public section

namespace Erdos1160

private theorem lift_normal_prime_sylow {G : Type} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (K : Subgroup G) [K.Normal]
    (hpow : p ^ (Nat.card K).factorization p = p)
    (h : HasNormalPrime p (FiniteGrp.of K)) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p := by
  change ∃ L : Subgroup K, L.Normal ∧ Nat.card L = p at h
  obtain ⟨L, hnormal, hL⟩ := h
  let P : Sylow p K := Sylow.ofCard L (hL.trans hpow.symm)
  let : L.Characteristic := P.characteristic_of_normal hnormal
  exact ⟨L.map K.subtype, inferInstance,
    (Subgroup.card_map_of_injective K.subtype_injective).trans hL⟩

private theorem card_normalizer_of_card_sylow {G : Type} [Group G] [Finite G]
    {p d c : ℕ} [Fact p.Prime] (P : Sylow p G) (hG : Nat.card G = c * d)
    (hd : Nat.card (Sylow p G) = d) : Nat.card (Subgroup.normalizer (P : Set G)) = c := by
  have h := (Subgroup.normalizer (P : Set G)).card_mul_index
  rw [← P.card_eq_index_normalizer, hd, hG] at h
  exact Nat.eq_of_mul_eq_mul_right (hd ▸ Nat.card_pos) h

private theorem order1716_normal_thirteen_of_twelve_sylow_eleven (G : FiniteGrp.{0})
    [Fact (Nat.Prime 11)] [Fact (Nat.Prime 13)] (hG : Nat.card G = 1716)
    (hP : ∀ P : Sylow 11 G, Nat.card P = 11) (hcount : Nat.card (Sylow 11 G) = 12) :
    HasNormalPrime 13 G := by
  let u := MulAction.toPermHom G (Sylow 11 G)
  let P : Sylow 11 G := default
  have hKle : u.ker ≤ Subgroup.normalizer (P : Set G) := by
    intro g hg
    apply Sylow.smul_eq_iff_mem_normalizer.mp
    exact congrArg (fun v : Equiv.Perm (Sylow 11 G) => v P) (MonoidHom.mem_ker.mp hg)
  have hHd : Nat.card (Subgroup.normalizer (P : Set G)) = 143 :=
    card_normalizer_of_card_sylow P hG hcount
  have hKdvd : Nat.card u.ker ∣ 143 := hHd ▸ Subgroup.card_dvd_of_le hKle
  have hKnd : ¬ 11 ∣ Nat.card u.ker :=
    not_dvd_card_sylow_action_ker_of_card_eq_prime hP (by rw [hcount]; decide)
  have hRdvd : Nat.card u.range ∣ Nat.factorial 12 := by
    simpa only [Nat.card_perm, hcount] using u.range.card_subgroup_dvd_card
  have hprod := Subgroup.card_ker_mul_card_range u
  rw [hG] at hprod
  have h13 : 13 ∣ Nat.card u.ker := by
    rcases (show Nat.Prime 13 by decide).dvd_mul.mp (hprod.symm ▸ (by decide : 13 ∣ 1716)) with h | h
    · exact h
    · exact ((by decide : ¬ 13 ∣ Nat.factorial 12) (h.trans hRdvd)).elim
  have hK : Nat.card u.ker = 13 := by
    have h := (by decide +kernel : ∀ d : Fin 144,
      d.val ∣ 143 → 13 ∣ d.val → ¬ 11 ∣ d.val → d.val = 13)
    exact h ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hKdvd)⟩ hKdvd h13 hKnd
  exact ⟨u.ker, inferInstance, hK⟩

private theorem card_centralizer_eq_prime_of_no_normal_complement
    {G : Type} [Group G] [Finite G] {p m : ℕ} [Fact p.Prime] (P : Sylow p G)
    (hP : Nat.card P = p) (hindex : P.index = m)
    (hH : Nat.card (Subgroup.normalizer (P : Set G)) = 2 * p)
    (hno : ¬ ∃ K : Subgroup G, K.Normal ∧ Nat.card K = m) :
    Nat.card (Subgroup.centralizer (P : Set G)) = p := by
  let C := Subgroup.centralizer (P : Set G)
  let H := Subgroup.normalizer (P : Set G)
  let : IsCyclic P := isCyclic_of_prime_card hP
  have hCH : C ≤ H := Subgroup.centralizer_le_normalizer _
  have hd : p ∣ Nat.card C := hP ▸ Subgroup.card_dvd_of_le (Subgroup.le_centralizer (H := (P : Subgroup G)))
  obtain ⟨a, ha⟩ := hd
  have ha2 : a ∣ 2 := by
    have h := Subgroup.card_dvd_of_le hCH
    rw [ha, hH, mul_comm 2 p] at h
    exact Nat.dvd_of_mul_dvd_mul_left (show 0 < p from (Fact.out : p.Prime).pos) h
  rcases (Nat.dvd_prime Nat.prime_two).mp ha2 with rfl | rfl
  · simpa only [Nat.mul_one] using ha
  have hHC : H ≤ C := (Subgroup.eq_of_le_of_card_ge hCH (by rw [ha, hH, mul_comm])).ge
  let K := (MonoidHom.transferSylow P hHC).ker
  have hK := MonoidHom.ker_transferSylow_isComplement' P hHC
  exact (hno ⟨K, inferInstance, hK.index_eq_card.symm.trans hindex⟩).elim

private theorem order1716_normal_thirteen_of_complement (G : FiniteGrp.{0})
    [Fact (Nat.Prime 13)] (K : Subgroup G) [K.Normal] (hK : Nat.card K = 156) :
    HasNormalPrime 13 G := by
  have h := exists_normal_prime_of_unique_sylow_count (G := K) (p := 13) (m := 12)
    (by decide) (by decide) (fun d hd hm => by
      have hb := Nat.le_of_dvd (by decide : 0 < 12) hd
      change d % 13 = 1 % 13 at hm
      omega) hK
  exact lift_normal_prime_sylow K (by rw [hK]; decide +kernel) h

private theorem order1716_normal_eleven_of_complement (G : FiniteGrp.{0})
    [Fact (Nat.Prime 11)] (K : Subgroup G) [K.Normal] (hK : Nat.card K = 132) :
    HasNormalPrime 11 G :=
  lift_normal_prime_sylow K (by rw [hK]; decide +kernel)
    (exists_normal_eleven_of_card_one_hundred_thirty_two (FiniteGrp.of K) hK)

/-- An order-1716 group has a normal prime subgroup or two large Sylow counts
with prime-order centralizers. -/
theorem order1716_sylow_cases (G : FiniteGrp.{0}) [Fact (Nat.Prime 11)]
    [Fact (Nat.Prime 13)] (hG : Nat.card G = 1716) :
    HasNormalPrime 11 G ∨ HasNormalPrime 13 G ∨
      (Nat.card (Sylow 11 G) = 78 ∧ Nat.card (Sylow 13 G) = 66 ∧
        (∀ P : Sylow 11 G, Nat.card (Subgroup.centralizer (P : Set G)) = 11) ∧
        (∀ P : Sylow 13 G, Nat.card (Subgroup.centralizer (P : Set G)) = 13)) := by
  let P : Sylow 11 G := default
  let Q : Sylow 13 G := default
  have hP (S : Sylow 11 G) : Nat.card S = 11 ∧ S.index = 156 :=
    sylow_card_index_of_card_eq_prime_pow_mul S (a := 1) (k := 156) hG (by decide)
  have hQ (S : Sylow 13 G) : Nat.card S = 13 ∧ S.index = 132 :=
    sylow_card_index_of_card_eq_prime_pow_mul S (a := 1) (k := 132) hG (by decide)
  have hcases11 := (by decide +kernel : ∀ d : Fin 157, d.val ∣ 156 →
    d.val ≡ 1 [MOD 11] → d.val = 1 ∨ d.val = 12 ∨ d.val = 78)
  have hcases13 := (by decide +kernel : ∀ d : Fin 133, d.val ∣ 132 →
    d.val ≡ 1 [MOD 13] → d.val = 1 ∨ d.val = 66)
  have hd11 : Nat.card (Sylow 11 G) ∣ 156 := (hP P).2 ▸ P.card_dvd_index
  have hd13 : Nat.card (Sylow 13 G) ∣ 132 := (hQ Q).2 ▸ Q.card_dvd_index
  rcases hcases11 ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd11)⟩ hd11
      (card_sylow_modEq_one 11 G) with h11 | h11 | h11
  · let : Subsingleton (Sylow 11 G) := Finite.card_le_one_iff_subsingleton.mp h11.le
    exact Or.inl ⟨P, P.normal_of_subsingleton, (hP P).1⟩
  · exact Or.inr (Or.inl (order1716_normal_thirteen_of_twelve_sylow_eleven G hG
      (fun S => (hP S).1) h11))
  rcases hcases13 ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd13)⟩ hd13
      (card_sylow_modEq_one 13 G) with h13 | h13
  · let : Subsingleton (Sylow 13 G) := Finite.card_le_one_iff_subsingleton.mp h13.le
    exact Or.inr (Or.inl ⟨Q, Q.normal_of_subsingleton, (hQ Q).1⟩)
  by_cases h156 : ∃ K : Subgroup G, K.Normal ∧ Nat.card K = 156
  · obtain ⟨K, hKn, hK⟩ := h156
    let : K.Normal := hKn
    exact Or.inr (Or.inl (order1716_normal_thirteen_of_complement G K hK))
  by_cases h132 : ∃ K : Subgroup G, K.Normal ∧ Nat.card K = 132
  · obtain ⟨K, hKn, hK⟩ := h132
    let : K.Normal := hKn
    exact Or.inl (order1716_normal_eleven_of_complement G K hK)
  exact Or.inr (Or.inr ⟨h11, h13,
    fun S => card_centralizer_eq_prime_of_no_normal_complement S (hP S).1 (hP S).2
      (card_normalizer_of_card_sylow S hG h11) h156,
    fun S => card_centralizer_eq_prime_of_no_normal_complement S (hQ S).1 (hQ S).2
      (card_normalizer_of_card_sylow S hG h13) h132⟩)

end Erdos1160
