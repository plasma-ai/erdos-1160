module

public import Erdos1160.Order2520SylowOrbit
import all Erdos1160.Order2520SylowFusion
import all Erdos1160.Order1980Simple
import all Erdos1160.Order1260SimpleDivisors
import Erdos1160.Order1040SylowFixedPoints

/-!
# Sylow seven and five counts for a simple group of order 2520
-/

@[expose] public section

open Subgroup Equiv MulAction

namespace Erdos1160

private theorem centralizer_card_of_normalizer_seventy {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] {p : ℕ} [Fact p.Prime] (P : Sylow p G) (hP : Nat.card P = p)
    (hi : 1 < P.index) (hN : Nat.card (normalizer (P : Set G)) = 70)
    (hcop : Nat.gcd 70 (p - 1) = 2) : Nat.card (centralizer (P : Set G)) = 35 := by
  let N := normalizer (P : Set G)
  let C := centralizer (P : Set G)
  let : IsCyclic P := isCyclic_of_prime_card hP
  let f := P.toSubgroup.normalizerMonoidHom
  have hAut : Nat.card (MulAut P) = p - 1 := by
    rw [IsCyclic.card_mulAut, hP, Nat.totient_prime (Fact.out : p.Prime)]
  have hd : Nat.card f.range ∣ 2 := hcop ▸ Nat.dvd_gcd (hN ▸ Subgroup.card_range_dvd f)
    (hAut ▸ f.range.card_subgroup_dvd_card)
  have hf2 : Nat.card f.range = 2 := by
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with h | h
    · exfalso
      apply noncentral_sylow_normalizer_of_simple P (hP.symm ▸ (Fact.out : p.Prime).one_lt) hi
      intro x hx
      have hf : f.ker = ⊤ := Subgroup.index_eq_one.mp ((Subgroup.index_ker f).trans h)
      have hk : (⟨x, hx⟩ : N) ∈ f.ker := hf.symm ▸ Subgroup.mem_top _
      change (⟨x, hx⟩ : N) ∈ P.toSubgroup.normalizerMonoidHom.ker at hk
      rwa [Subgroup.normalizerMonoidHom_ker] at hk
    · exact h
  have hker : Nat.card f.ker = Nat.card C := by
    change Nat.card P.toSubgroup.normalizerMonoidHom.ker = _
    rw [Subgroup.normalizerMonoidHom_ker]
    exact Nat.card_congr (subgroupOfEquivOfLe (centralizer_le_normalizer (P : Set G))).toEquiv
  have he := card_ker_mul_card_range f
  change Nat.card f.ker * Nat.card f.range = Nat.card (normalizer (P : Set G)) at he
  rw [hker, hf2, hN] at he
  change Nat.card C = 35
  omega

private theorem inverts_of_odd_centralizer {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (P : Sylow p G) (hP : Nat.card P = p)
    (hC : Nat.card (centralizer (P : Set G)) = 35) {t : G} (ht : orderOf t = 2)
    (htN : t ∈ normalizer (P : Set G)) : InvertsSubgroup t P := by
  apply (involution_centralizes_or_inverts_prime_subgroup P.toSubgroup hP
    (ht ▸ pow_orderOf_eq_one t) htN).resolve_left
  intro h
  let u : centralizer (P : Set G) := ⟨t, h⟩
  have hu : orderOf u = 2 := (Subgroup.orderOf_coe u).symm.trans ht
  exact (by decide : ¬ 2 ∣ 35) (hC ▸ hu ▸ orderOf_dvd_natCard u)

private theorem order2520_not_thirty_six_sylow_sevens {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hns : ¬ Group.IsSolvable G) (hG : Nat.card G = 2520)
    (h36 : Nat.card (Sylow 7 G) = 36) : False := by
  classical
  let : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 7 G := default
  let N := normalizer (P : Set G)
  have hP (R : Sylow 7 G) : Nat.card R = 7 ∧ R.index = 360 :=
    sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 360) hG (by decide)
  have hN : Nat.card N = 70 := by
    have hi := P.card_eq_index_normalizer
    rw [h36] at hi
    have he := N.card_mul_index
    change Nat.card N * (normalizer (P : Set G)).index = Nat.card G at he
    rw [← hi, hG] at he
    omega
  obtain ⟨D, hD, hDC⟩ := prime_sylow_commuting_subgroup_of_dvd_normalizer P (hP P).1
    (q := 5) (by rw [hN]; decide) (by decide)
  let Q : Sylow 5 G := Sylow.ofCard D (by rw [hD, hG]; decide +kernel)
  have hQ (R : Sylow 5 G) : Nat.card R = 5 ∧ R.index = 504 :=
    sylow_card_index_of_card_eq_prime_pow_mul R (a := 1) (k := 504) hG (by decide)
  have hQN : Q.toSubgroup ≤ N := hDC.trans (centralizer_le_normalizer _)
  let M := normalizer (Q : Set G)
  have hNM : N ≤ M := by
    let Q' := Q.subtype hQN
    have hQ' : Nat.card Q' = 5 :=
      (Nat.card_congr (subgroupOfEquivOfLe hQN).toEquiv).trans (hQ Q).1
    have hi : Q'.index = 14 := by
      have he := Q'.card_mul_index
      rw [hQ', hN] at he
      omega
    have hd : Nat.card (Sylow 5 N) ∣ 14 := hi ▸ Q'.card_dvd_index
    have h : ∀ d ∈ (14 : ℕ).divisors, d ≡ 1 [MOD 5] → d = 1 := by decide
    let : Subsingleton (Sylow 5 N) := Finite.card_le_one_iff_subsingleton.mp
      (h _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 5 N)).le
    exact (normal_subgroupOf_iff_le_normalizer hQN).mp Q'.normal_of_subsingleton
  have hM : Nat.card M = 70 := by
    have hd : Nat.card (Sylow 5 G) ∣ 504 := (hQ Q).2 ▸ Q.card_dvd_index
    have h1 : Nat.card (Sylow 5 G) ≠ 1 := fun h => false_of_unique_prime_sylow hns Q (hQ Q).1 h
    have h6 : Nat.card (Sylow 5 G) ≠ 6 := by
      intro h
      have hf := card_dvd_of_injective _ (simple_sylow_action_injective (fun R => (hQ R).1)
        (by rw [h]; decide))
      rw [Nat.card_perm, h, hG] at hf
      exact (by decide : ¬ 2520 ∣ (6 : ℕ).factorial) hf
    have hm : Nat.card M * Nat.card (Sylow 5 G) = 2520 := by
      rw [Q.card_eq_index_normalizer]
      exact M.card_mul_index.trans hG
    have hdiv : 70 ∣ Nat.card M := hN ▸ card_dvd_of_le hNM
    have he : Nat.card M = 2520 / Nat.card (Sylow 5 G) := by
      rw [← hm, Nat.mul_div_cancel _ Nat.card_pos]
    have h : ∀ d ∈ (504 : ℕ).divisors, d ≡ 1 [MOD 5] → d ≠ 1 → d ≠ 6 →
        70 ∣ 2520 / d → 2520 / d = 70 := by decide +kernel
    exact he.trans (h _ (Nat.mem_divisors.mpr ⟨hd, by decide⟩) (card_sylow_modEq_one 5 G)
      h1 h6 (he ▸ hdiv))
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := N) 2 (by rw [hN]; decide)
  let t : G := u
  have ht : orderOf t = 2 := (Subgroup.orderOf_coe u).trans hu
  have htP := inverts_of_odd_centralizer P (hP P).1 (centralizer_card_of_normalizer_seventy
    P (hP P).1 (by rw [(hP P).2]; decide) hN (by decide)) ht u.property
  have htQ := inverts_of_odd_centralizer Q (hQ Q).1 (centralizer_card_of_normalizer_seventy
    Q (hQ Q).1 (by rw [(hQ Q).2]; decide) hM (by decide)) ht (hNM u.property)
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [(hP P).1])
  obtain ⟨b, hb⟩ := exists_prime_orderOf_dvd_card' (G := Q) 5 (by rw [(hQ Q).1])
  let x : G := a
  let y : G := b
  have hx : orderOf x = 7 := (Subgroup.orderOf_coe a).trans ha
  have hy : orderOf y = 5 := (Subgroup.orderOf_coe b).trans hb
  have hxy : Commute x y := Subgroup.mem_centralizer_iff.mp (hDC b.property) a a.property
  let z := x * y
  have hz : orderOf z = 35 := by
    change orderOf (x * y) = 35
    rw [hxy.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hy]; decide), hx, hy]
  have hzN : z ∈ N := N.mul_mem (Subgroup.le_normalizer a.property) (hQN b.property)
  let X := Sylow 7 G
  let f := MulAction.toPermHom G X
  have hf : Function.Injective f := simple_sylow_action_injective (fun R => (hP R).1)
    (by rw [h36]; decide)
  have h7ne : z ^ 7 ≠ 1 := fun h => (by decide : ¬ 35 ∣ 7) (hz ▸ orderOf_dvd_iff_pow_eq_one.mpr h)
  obtain ⟨Y, hY⟩ : ∃ Y : X, z ^ 7 • Y ≠ Y := by
    by_contra! hall
    have he : f (z ^ 7) = 1 := Equiv.ext hall
    exact h7ne (hf (he.trans f.map_one.symm))
  have hYP : Y ≠ P := by
    rintro rfl
    exact hY (Sylow.smul_eq_iff_mem_normalizer.mpr (N.pow_mem hzN 7))
  have h5 : z ^ 5 • Y ≠ Y := by
    intro h
    have hzP : zpowers (z ^ 5) = P.toSubgroup := by
      refine eq_of_le_of_card_ge (zpowers_le.mpr ?_) ?_
      · change (x * y) ^ 5 ∈ P
        rw [hxy.mul_pow, show y ^ 5 = 1 from hy ▸ pow_orderOf_eq_one y, mul_one]
        exact P.pow_mem a.property 5
      · rw [Nat.card_zpowers, orderOf_pow, hz, (hP P).1]
        decide
    have hn : P.toSubgroup ≤ normalizer (Y : Set G) := hzP ▸
      zpowers_le.mpr (Sylow.smul_eq_iff_mem_normalizer.mp h)
    have he := P.isPGroup'.inf_normalizer_sylow Y
    rw [inf_of_le_left hn] at he
    exact hYP (Sylow.ext (P.is_maximal' Y.isPGroup' (he.le.trans inf_le_right)))
  have hΩ := orbitQuotient_zpowers_le_two_of_order_thirty_five hz h36 Y h5 hY
  have hinv : InvertsSubgroup t (zpowers z) := by
    let e := MulAut.conj t
    have he : e z = z⁻¹ := by
      change e (x * y) = (x * y)⁻¹
      rw [map_mul, show e x = x⁻¹ from htP x a.property, show e y = y⁻¹ from htQ y b.property,
        mul_inv_rev, hxy.inv_left.inv_right.eq]
    intro g hg
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.mp hg
    change e (z ^ k) = (z ^ k)⁻¹
    rw [map_zpow, he, inv_zpow]
  have hle : Nat.card (fixedBy X t) ≤ 2 := by
    apply LE.le.trans _ hΩ
    apply card_fixedPoints_le_orbitQuotient_of_inverts (P := zpowers z)
      (by rw [Nat.card_zpowers, hz]; decide) (t • ·)
    intro g U
    change t • ((g : G) • U) = ((g : G)⁻¹) • (t • U)
    rw [← mul_smul, ← mul_smul, mul_inv_eq_iff_eq_mul.mp (hinv g g.property)]
  let : Nonempty (fixedBy X t) := ⟨⟨P, Sylow.smul_eq_iff_mem_normalizer.mpr u.property⟩⟩
  have hpos : 0 < Nat.card (fixedBy X t) := Nat.card_pos
  let : Fintype X := Fintype.ofFinite _
  have hs := sign_eq_one_of_simple_of_two_lt_card (by rw [hG]; decide) f t
  have hp : f t ^ 2 = 1 := by rw [← map_pow, show t ^ 2 = 1 from ht ▸ pow_orderOf_eq_one t, map_one]
  have hm := card_fixedPoints_modEq_four_of_sign_eq_one (f t) hp hs
  have hm' : Nat.card (fixedBy X t) ≡ Nat.card X [MOD 4] := by
    change Nat.card (Function.fixedPoints (f t)) ≡ Nat.card X [MOD 4]
    simpa only [Nat.card_eq_fintype_card] using hm
  change Nat.card (fixedBy X t) % 4 = Nat.card (Sylow 7 G) % 4 at hm'
  rw [h36] at hm'
  omega

/-- The possible Sylow counts in the simple order-2520 residual. -/
theorem order2520_simple_sylow_seven_and_five_counts {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hns : ¬ Group.IsSolvable G) (hG : Nat.card G = 2520) :
    Nat.card (Sylow 7 G) = 120 ∧ (Nat.card (Sylow 5 G) = 21 ∨ Nat.card (Sylow 5 G) = 126) := by
  have h120 := (order2520_simple_sylow_seven_cases hns hG).resolve_left
    (order2520_not_thirty_six_sylow_sevens hns hG)
  exact ⟨h120, order2520_sylow_five_cases_of_seven_count_120 hns hG h120⟩

end Erdos1160
