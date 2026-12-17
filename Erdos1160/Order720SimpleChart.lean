module

public import Erdos1160.Order720SylowChart

import all Erdos1160.Order720RadicalFree
import all Erdos1160.Order720SharedThreeNormalizer
import Erdos1160.Order720SharedThreeFixedPoints
import Erdos1160.TISylowOrbit

/-!
# The degree-ten chart for the simple family at order 720
-/

@[expose] public section

open Equiv

namespace Erdos1160

private theorem simple_order720_sylow_five_card {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (hG : Nat.card G = 720) : Nat.card (Sylow 5 G) = 36 := by
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P : Sylow 5 G := default
  have hP : Nat.card P = 5 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 1) (k := 144) hG (by decide)).1
  have hmin : 7 ≤ Nat.card (Sylow 5 G) := P.card_eq_index_normalizer ▸
    simple_order720_index_ge_seven hG _ (simple_order720_proper_normalizer hG
      (by rw [hP]; decide) (by rw [hP]; decide))
  rcases order720_sylow_five_cases hG with h | h | h | h
  · omega
  · omega
  · obtain ⟨K, hn, hK⟩ := order720_normal_complement_of_sixteen_sylow_five hG h
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal K with hb | ht
    · rw [hb, Subgroup.card_bot] at hK
      contradiction
    · rw [ht, Subgroup.card_top, hG] at hK
      contradiction
  · exact h

private theorem simple_order720_sylow_three_ti {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] [Fact (Nat.Prime 3)] (hG : Nat.card G = 720)
    {P R : Sylow 3 G} {x : G} (hx : x ≠ 1) (hxP : x ∈ (P : Subgroup G))
    (hxR : x ∈ (R : Subgroup G)) : P = R := by
  by_contra hPR
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hP (Q : Sylow 3 G) : Nat.card Q = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 80) hG (by decide)).1
  let D := (P : Subgroup G) ⊓ (R : Subgroup G)
  have hxD : x ∈ D := ⟨hxP, hxR⟩
  have hdvd : Nat.card D ∣ 3 ^ 2 := by
    rw [← show Nat.card P = 3 ^ 2 from hP P]
    exact Subgroup.card_dvd_of_le (show D ≤ (P : Subgroup G) from inf_le_left)
  obtain ⟨r, hr, hd⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd
  have hD : Nat.card D = 3 := by
    interval_cases r
    · have hb := D.eq_bot_of_card_eq hd
      rw [hb] at hxD
      exact (hx (Subgroup.mem_bot.mp hxD)).elim
    · exact hd
    · have hDP : D = (P : Subgroup G) := Subgroup.eq_of_le_of_card_ge inf_le_left
        ((hP P).trans hd.symm).le
      have hDR : D = (R : Subgroup G) := Subgroup.eq_of_le_of_card_ge inf_le_right
        ((hP R).trans hd.symm).le
      exact (hPR (Sylow.ext (hDP.symm.trans hDR))).elim
  have hN := simple_order720_shared_three_normalizer_card hG (simple_order720_sylow_five_card hG)
    hPR D hD inf_le_left inf_le_right
  exact simple_order720_no_shared_three_normalizer_seventy_two hG hPR D hD inf_le_left inf_le_right hN

private theorem exists_order720_regular_sylow_three_label {G : Type*} [Group G] [Finite G]
    [Fact (Nat.Prime 3)] (hG : Nat.card G = 720) (h3 : Nat.card (Sylow 3 G) = 10)
    (hti : ∀ {P Q : Sylow 3 G} {x : G}, x ≠ 1 → x ∈ (P : Subgroup G) → x ∈ (Q : Subgroup G) → P = Q)
    (P : Sylow 3 G) : ∃ e : Option P ≃ Sylow 3 G, e none = P ∧
      ∀ (a : P) (x : Option P), (a : G) • e x = e (x.map (a * ·)) := by
  classical
  obtain ⟨Q, hQP⟩ : ∃ Q : Sylow 3 G, Q ≠ P := by
    by_contra! he
    let : Subsingleton (Sylow 3 G) := ⟨fun Q R => (he Q).trans (he R).symm⟩
    have hle := Finite.card_le_one_iff_subsingleton.mpr (inferInstance : Subsingleton (Sylow 3 G))
    omega
  have hfix (a : P) : (a : G) • P = P := Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer a.2)
  let f (a : P) : {R : Sylow 3 G // R ≠ P} := ⟨(a : G) • Q, by
    intro he
    have hh := congrArg (fun R : Sylow 3 G => ((a : G)⁻¹) • R) he
    have hi : ((a : G)⁻¹) • P = P := hfix a⁻¹
    exact hQP (by simpa only [← mul_smul, inv_mul_cancel, one_smul, hi] using hh)⟩
  have hf : Function.Injective f := by
    intro a b h
    have he : (a : G) • Q = (b : G) • Q := congrArg Subtype.val h
    have hfixQ : ((a : G)⁻¹ * b) • Q = Q := by
      rw [mul_smul, ← he, ← mul_smul, inv_mul_cancel, one_smul]
    have hab : (a : G)⁻¹ * b ∈ (P : Subgroup G) ⊓ Subgroup.normalizer (Q : Set G) :=
      ⟨P.mul_mem (P.inv_mem a.property) b.property, Sylow.smul_eq_iff_mem_normalizer.mp hfixQ⟩
    rw [P.isPGroup'.inf_normalizer_sylow Q] at hab
    have h1 : (a : G)⁻¹ * b = 1 := by
      by_contra hn
      exact hQP (hti hn hab.1 hab.2).symm
    exact Subtype.ext (inv_mul_eq_one.mp h1)
  have hsize : Nat.card P = Nat.card {R : Sylow 3 G // R ≠ P} := by
    have he := Nat.card_congr (Equiv.optionSubtypeNe P)
    rw [Finite.card_option, h3] at he
    rw [(sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 80) hG (by decide)).1]
    omega
  let e0 := Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hf, hsize⟩)
  let e := (Equiv.optionCongr e0).trans (Equiv.optionSubtypeNe P)
  refine ⟨e, rfl, ?_⟩
  intro a x
  cases x with
  | none => exact hfix a
  | some b =>
    change (a : G) • (b : G) • Q = ((a * b : P) : G) • Q
    exact (mul_smul (a : G) (b : G) Q).symm

/-- Simple groups of order 720 are covered by the degree-ten count. -/
theorem simple_order720_degree_ten_chart (G : FiniteGrp.{0}) [IsSimpleGroup G]
    (hG : Nat.card G = 720) : HasOrder720DegreeTenChart G := by
  classical
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := default
  obtain ⟨hP, hPi⟩ := sylow_card_index_of_card_eq_prime_pow_mul P
    (a := 2) (k := 80) hG (by decide)
  have hmin : 7 ≤ Nat.card (Sylow 3 G) := P.card_eq_index_normalizer ▸
    simple_order720_index_ge_seven hG _ (simple_order720_proper_normalizer hG
      (by rw [hP]; decide) (by rw [hP]; decide))
  have hd : Nat.card (Sylow 3 G) ∣ 80 := hPi ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one_of_trivial_intersections P
    (fun hx hP' hR' => simple_order720_sylow_three_ti hG hx hP' hR')
  rw [hP] at hm
  have htest : ∀ i : Fin 81, 7 ≤ i.val → i.val ∣ 80 → i.val ≡ 1 [MOD 9] → i.val = 10 := by
    decide +kernel
  have h3 : Nat.card (Sylow 3 G) = 10 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hmin hd hm
  let u := MulAction.toPermHom G (Sylow 3 G)
  have htop : u.ker ≠ ⊤ := by
    intro h
    let : Nontrivial (Sylow 3 G) := Finite.one_lt_card_iff_nontrivial.mp (by rw [h3]; decide)
    obtain ⟨Q, hQP⟩ := exists_ne P
    obtain ⟨x, hx⟩ := MulAction.exists_smul_eq G P Q
    have hxu := MonoidHom.mem_ker.mp (show x ∈ u.ker from h.symm ▸ Subgroup.mem_top x)
    have he := congrArg (fun y : Perm (Sylow 3 G) => y P) hxu
    exact hQP (hx.symm.trans he)
  have hu := (MonoidHom.ker_eq_bot_iff u).mp
    ((IsSimpleGroup.eq_bot_or_eq_top_of_normal u.ker).resolve_right htop)
  obtain ⟨e, heP, he⟩ := exists_order720_regular_sylow_three_label hG h3
    (fun hx hP' hR' => simple_order720_sylow_three_ti hG hx hP' hR') P
  exact order720_degree_ten_chart_of_regular_sylow_three G hG h3 hu P e heP he

end Erdos1160

/-- info: 'Erdos1160.simple_order720_degree_ten_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.simple_order720_degree_ten_chart
