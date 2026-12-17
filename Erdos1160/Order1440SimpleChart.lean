module

public import Erdos1160.Order1440NormalSimpleChart

import all Erdos1160.Order1440SharedThreeNormalizer
import Erdos1160.TISylowOrbit

/-!
# The degree-ten chart for simple groups of order 1440
-/

@[expose] public section

open Equiv

namespace Erdos1160

/-- Excluding shared order-three subgroups forces the faithful Sylow-three
chart for a simple group of order 1440. -/
theorem simple_order1440_degree_ten_chart_of_no_shared_three (G : FiniteGrp.{0})
    [IsSimpleGroup G] [Fact (Nat.Prime 3)] [Fact (Nat.Prime 5)] (hG : Nat.card G = 1440)
    (h5 : ∀ P : Sylow 5 G, Nat.card (Subgroup.normalizer (P : Set G)) = 40)
    (h72 : ∀ {P R : Sylow 3 G}, P ≠ R → ∀ D : Subgroup G, Nat.card D = 3 →
      D ≤ (P : Subgroup G) → D ≤ (R : Subgroup G) →
      Nat.card (Subgroup.normalizer (D : Set G)) = 72 → False)
    (h144 : ∀ {P R : Sylow 3 G}, P ≠ R → ∀ D : Subgroup G, Nat.card D = 3 →
      D ≤ (P : Subgroup G) → D ≤ (R : Subgroup G) →
      Nat.card (Subgroup.normalizer (D : Set G)) = 144 → False) :
    HasOrder1440DegreeTenChart G := by
  classical
  have hP (Q : Sylow 3 G) : Nat.card Q = 9 :=
    (sylow_card_index_of_card_eq_prime_pow_mul Q (a := 2) (k := 160) hG (by decide)).1
  have hti {P R : Sylow 3 G} {x : G} (hx : x ≠ 1) (hxP : x ∈ (P : Subgroup G))
      (hxR : x ∈ (R : Subgroup G)) : P = R := by
    by_contra hPR
    let D := (P : Subgroup G) ⊓ (R : Subgroup G)
    have hxD : x ∈ D := ⟨hxP, hxR⟩
    have hdvd : Nat.card D ∣ 3 ^ 2 := by
      rw [← show Nat.card P = 3 ^ 2 from hP P]
      exact Subgroup.card_dvd_of_le (show D ≤ (P : Subgroup G) from inf_le_left)
    obtain ⟨r, hr, hd⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hdvd
    have hD : Nat.card D = 3 := by
      have hcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · have hb := D.eq_bot_of_card_eq hd
        rw [hb] at hxD
        exact (hx (Subgroup.mem_bot.mp hxD)).elim
      · exact hd
      · have hDP : D = (P : Subgroup G) := Subgroup.eq_of_le_of_card_ge inf_le_left
          ((hP P).trans hd.symm).le
        have hDR : D = (R : Subgroup G) := Subgroup.eq_of_le_of_card_ge inf_le_right
          ((hP R).trans hd.symm).le
        exact (hPR (Sylow.ext (hDP.symm.trans hDR))).elim
    rcases simple_order1440_shared_three_normalizer_card hG h5 hPR D hD
        inf_le_left inf_le_right with hN | hN
    · exact h72 hPR D hD inf_le_left inf_le_right hN
    · exact h144 hPR D hD inf_le_left inf_le_right hN
  let P : Sylow 3 G := default
  have hPi : P.index = 160 :=
    (sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) (k := 160) hG (by decide)).2
  have hmin : 7 ≤ Nat.card (Sylow 3 G) := P.card_eq_index_normalizer ▸
    simple_order1440_index_ge_seven hG _ (simple_order1440_proper_normalizer hG
      (by rw [hP P]; decide) (by rw [hP P]; decide))
  have hd : Nat.card (Sylow 3 G) ∣ 160 := hPi ▸ P.card_dvd_index
  have hm := card_sylow_modEq_one_of_trivial_intersections P (fun hx hP' hR' => hti hx hP' hR')
  rw [hP P] at hm
  have htest : ∀ i : Fin 161, 7 ≤ i.val → i.val ∣ 160 → i.val ≡ 1 [MOD 9] → i.val = 10 := by
    decide +kernel
  have h3 : Nat.card (Sylow 3 G) = 10 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hmin hd hm
  let u := MulAction.toPermHom G (Sylow 3 G)
  have htop : u.ker ≠ ⊤ := by
    intro h
    let : Nontrivial (Sylow 3 G) := Finite.one_lt_card_iff_nontrivial.mp (by rw [h3]; decide)
    obtain ⟨Q, hQP⟩ := exists_ne P
    obtain ⟨x, hx⟩ := MulAction.exists_smul_eq G P Q
    have hxker : x ∈ u.ker := by rw [h]; exact Subgroup.mem_top x
    have hxu := MonoidHom.mem_ker.mp hxker
    have he := congrArg (fun y : Perm (Sylow 3 G) => y P) hxu
    exact hQP (hx.symm.trans he)
  have hu := (MonoidHom.ker_eq_bot_iff u).mp
    ((IsSimpleGroup.eq_bot_or_eq_top_of_normal u.ker).resolve_right htop)
  exact order1440_degree_ten_chart_of_sylow_three_ti G hG h3 hu (fun hx hP' hR' => hti hx hP' hR')

end Erdos1160

/-- info: 'Erdos1160.simple_order1440_degree_ten_chart_of_no_shared_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.simple_order1440_degree_ten_chart_of_no_shared_three
