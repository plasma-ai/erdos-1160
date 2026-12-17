module

public import Erdos1160.SharedSylowPrimeIndex
import all Erdos1160.SmallProperSylowFiveSquare
import all Erdos1160.Order3444Solvable
import Erdos1160.SeedThirteenPrimeSocleDivisors

@[expose] public section

open Subgroup

namespace Erdos1160

/-- A prime-order element of a line normalizer centralizes the line if its order is coprime to p-1. -/
theorem exists_reciprocal_sylow_normalizer_for_line {G : Type*} [Group G] [Finite G]
    {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (L : Subgroup G) (hL : Nat.card L = p)
    (hcop : q.Coprime (p - 1)) (hQ : ∀ Q : Sylow q G, Nat.card Q = q)
    (hd : q ∣ Nat.card (normalizer (L : Set G))) :
    ∃ Q : Sylow q G, p ∣ Nat.card (normalizer (Q : Set G)) := by
  let H := normalizer (L : Set G)
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := H) q hd
  let C := zpowers (x : G)
  have hc : Nat.card C = q := (Nat.card_zpowers _).trans ((Subgroup.orderOf_coe x).trans hx)
  have hz : C ≤ centralizer (L : Set G) :=
    le_centralizer_of_coprime_prime_normalizer L C hL (zpowers_le.mpr x.property) (hc.symm ▸ hcop)
  have hq : IsPGroup q C := IsPGroup.of_card (n := 1) (by rwa [pow_one])
  obtain ⟨Q, hCQ⟩ := hq.exists_le_sylow
  have he : C = Q.toSubgroup := eq_of_le_of_card_ge hCQ (by rw [hc, hQ Q])
  have hQC : Q.toSubgroup ≤ centralizer (L : Set G) := he ▸ hz
  have hLN : L ≤ normalizer (Q : Set G) := (le_centralizer_iff.mp hQC).trans (centralizer_le_normalizer _)
  exact ⟨Q, hL ▸ card_dvd_of_le hLN⟩

/-- When the Sylow count differs from one modulo 25, the common line has a large normalizer. -/
theorem exists_five_line_of_large_normalizer {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {m : ℕ} (hG : Nat.card G = 25 * m) (hm : ¬ 5 ∣ m) (hm1 : 1 < m)
    (hcnt : ∀ r ∈ m.divisors, r ≡ 1 [MOD 5] → r = 1 ∨ ¬ 25 ∣ r - 1) :
    ∃ L : Subgroup G, Nat.card L = 5 ∧ 275 ≤ Nat.card (normalizer (L : Set G)) := by
  classical
  let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  let P₀ : Sylow 5 G := default
  have hP (P : Sylow 5 G) : Nat.card P = 25 ∧ P.index = m :=
    sylow_card_index_of_card_eq_prime_pow_mul P (a := 2) hG hm
  have hone : Nat.card (Sylow 5 G) ≠ 1 := by
    intro he
    let : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp he.le
    let : P₀.toSubgroup.Normal := P₀.normal_of_subsingleton
    have hp := (hP P₀).1
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P₀.toSubgroup with hb | ht
    · rw [hb, card_bot] at hp
      contradiction
    · rw [ht, card_top, hG] at hp
      omega
  have hh := hcnt _ (Nat.mem_divisors.mpr ⟨(hP P₀).2 ▸ P₀.card_dvd_index, by omega⟩) (card_sylow_modEq_one 5 G)
  obtain ⟨P, Q, hne, hL⟩ := exists_shared_sylow_subgroup_of_count (p := 5) (u := 25) (v := 5)
    (fun P => (hP P).1) (by decide) (hh.resolve_left hone) (by decide +kernel)
  let L := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (L : Set G)
  have hle (T : Sylow 5 G) (hLT : L ≤ T) : T.toSubgroup ≤ H := by
    let : IsMulCommutative T := IsPGroup.isMulCommutative_of_card_eq_prime_sq (p := 5) (hP T).1
    exact (le_centralizer_iff.mp (hLT.trans (Subgroup.le_centralizer (H := T.toSubgroup)))).trans
      (centralizer_le_normalizer _)
  refine ⟨L, hL, ?_⟩
  by_contra! h
  exact hne (sylow_five_eq_in_small_subgroup h (hP P).1 (hle P inf_le_left) (hle Q inf_le_right))

end Erdos1160
