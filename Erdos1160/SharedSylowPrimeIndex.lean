module

public import Erdos1160.SylowCore
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Subgroup.Simple

@[expose] public section

open Finset MulAction Subgroup

namespace Erdos1160

/-- An orbit of length p gives two Sylow subgroups sharing a subgroup of index p. -/
theorem exists_shared_sylow_subgroup_of_count {G : Type*} [Group G] [Finite G]
    {p u v : ℕ} [Fact p.Prime] (hP : ∀ P : Sylow p G, Nat.card P = u)
    (hu : 0 < u) (hc : ¬ p ^ 2 ∣ Nat.card (Sylow p G) - 1)
    (hdv : ∀ d ∈ u.divisors, d < u → d ≠ v → p ^ 2 ∣ u / d) :
    ∃ P Q : Sylow p G, P ≠ Q ∧ Nat.card ↥((P : Subgroup G) ⊓ (Q : Subgroup G)) = v := by
  classical
  by_contra! h
  let P : Sylow p G := default
  let s : Set (Sylow p G) := {P}
  let A : SubMulAction P (Sylow p G) :=
    { carrier := sᶜ
      smul_mem' := by
        intro g Q hQ
        change Q ≠ P at hQ
        change g • Q ≠ P
        intro he
        have hf : g⁻¹ • P = P :=
          Sylow.smul_eq_iff_mem_normalizer.mpr (Subgroup.le_normalizer (g⁻¹).2)
        apply hQ
        calc
          Q = g⁻¹ • (g • Q) := (inv_smul_smul _ _).symm
          _ = P := by rw [he, hf] }
  have hdiv (Q : A) : p ^ 2 ∣ Nat.card (P ⧸ stabilizer P Q) := by
    let R := (P : Subgroup G) ⊓ (Q.val : Subgroup G)
    have hQ : (Q.val : Sylow p G) ≠ P := Q.property
    have hstab : stabilizer P Q = R.subgroupOf (P : Subgroup G) := by
      ext x
      change x • Q = Q ↔ (x : G) ∈ R
      constructor
      · intro hx
        have hfix : (x : G) • Q.val = Q.val := congrArg Subtype.val hx
        have hxN : (x : G) ∈ (P : Subgroup G) ⊓ Subgroup.normalizer (Q.val : Set G) :=
          ⟨x.property, Sylow.smul_eq_iff_mem_normalizer.mp hfix⟩
        rwa [P.isPGroup'.inf_normalizer_sylow Q.val] at hxN
      · intro hx
        change (x : G) ∈ (P : Subgroup G) ⊓ (Q.val : Subgroup G) at hx
        rw [← P.isPGroup'.inf_normalizer_sylow Q.val] at hx
        exact Subtype.ext (Sylow.smul_eq_iff_mem_normalizer.mpr hx.2)
    have hlt : R < (P : Subgroup G) := lt_of_le_of_ne inf_le_left fun he => by
      apply hQ
      apply Sylow.ext
      have hle : (P : Subgroup G) ≤ (Q.val : Subgroup G) :=
        he.ge.trans inf_le_right
      exact (Subgroup.eq_of_le_of_card_ge hle ((hP Q.val).trans (hP P).symm).le).symm
    have hd : Nat.card R ∣ u := hP P ▸ Subgroup.card_dvd_of_le (show R ≤ (P : Subgroup G) from inf_le_left)
    have hcard : Nat.card (stabilizer P Q) = Nat.card R := by
      rw [hstab]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show R ≤ (P : Subgroup G) from inf_le_left)).toEquiv
    rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, hP P, hcard]
    exact hdv _ (Nat.mem_divisors.mpr ⟨hd, hu.ne'⟩) ((Subgroup.card_lt_of_lt hlt).trans_eq (hP P))
      (h P Q.val hQ.symm)
  let D := Quotient (orbitRel P A)
  let : Fintype D := Fintype.ofFinite D
  let e := selfEquivSigmaOrbitsQuotientStabilizer P A
  have hsum : p ^ 2 ∣ Nat.card A := by
    rw [Nat.card_congr e, Nat.card_sigma]
    exact Finset.dvd_sum fun d _ => hdiv d.out
  have ha := Set.ncard_add_ncard_compl s
  rw [show s.ncard = 1 from Set.ncard_singleton P] at ha
  change 1 + Nat.card A = Nat.card (Sylow p G) at ha
  exact hc ((by omega : Nat.card A = Nat.card (Sylow p G) - 1) ▸ hsum)

/-- The shared subgroup has a proper normalizer containing at least p+1 Sylow subgroups. -/
theorem exists_small_index_and_sylow_count_of_shared_sylow_test {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {p a m n u v : ℕ} (hp : p.Prime) (hG : Nat.card G = n)
    (hn : n = p ^ a * m) (hm : ¬ p ∣ m) (hu : p ^ a = u) (hv : 1 < v)
    (hvu : v * p = u) (hmin : u.minFac = p) (hlt : u < n)
    (hc : ∀ c ∈ m.divisors, c ≡ 1 [MOD p] → c = 1 ∨ ¬ p ^ 2 ∣ c - 1)
    (ht : ∀ d ∈ u.divisors, d < u → d ≠ v → p ^ 2 ∣ u / d) :
    ∃ H : Subgroup G, H ≠ ⊤ ∧ n ∣ H.index.factorial ∧ (u * (p + 1)) * H.index ≤ n ∧
      ∃ b c : ℕ, 1 < b ∧ b ≡ 1 [MOD p] ∧ b ∣ c ∧ (u * c) * H.index = n := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have hP (P : Sylow p G) : Nat.card P = u ∧ P.index = m := by
    simpa only [hu] using sylow_card_index_of_card_eq_prime_pow_mul P (a := a) (k := m) (hG.trans hn) hm
  let P₀ : Sylow p G := default
  have hcnt : Nat.card (Sylow p G) ≠ 1 := by
    intro he
    let : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp he.le
    let : P₀.toSubgroup.Normal := P₀.normal_of_subsingleton
    have hh := (hP P₀).1
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal P₀.toSubgroup with hb | ht
    · rw [hb, card_bot] at hh
      have := Nat.mul_le_mul_right p hv.le
      have := hp.one_lt
      omega
    · rw [ht, card_top, hG] at hh
      omega
  have hd := hc _ (Nat.mem_divisors.mpr ⟨(hP P₀).2 ▸ P₀.card_dvd_index,
    (hP P₀).2 ▸ P₀.toSubgroup.index_ne_zero_of_finite⟩) (card_sylow_modEq_one p G)
  obtain ⟨P, Q, hne, hR⟩ := exists_shared_sylow_subgroup_of_count (fun P => (hP P).1)
    ((hP P₀).1 ▸ Nat.card_pos) (hd.resolve_left hcnt) ht
  let R := P.toSubgroup ⊓ Q.toSubgroup
  let H := normalizer (R : Set G)
  have hle (T : Sylow p G) (hRT : R ≤ T) : T.toSubgroup ≤ H := by
    let U := R.subgroupOf T.toSubgroup
    have hU : Nat.card U = v := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRT).toEquiv).trans hR
    have hidx : U.index = (Nat.card T).minFac := by
      rw [Subgroup.index_eq_card_div, hU, (hP T).1, hmin, ← hvu, Nat.mul_div_cancel_left _ (by omega)]
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer hRT).mp (Subgroup.normal_of_index_eq_minFac_card hidx)
  have hPH := hle P inf_le_left
  have hQH := hle Q inf_le_right
  have hHt : H ≠ ⊤ := by
    intro he
    let : R.Normal := Subgroup.normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R with hb | ht
    · change Nat.card R = v at hR
      rw [hb, Subgroup.card_bot] at hR
      omega
    · change Nat.card R = v at hR
      rw [ht, Subgroup.card_top, hG] at hR
      have hpos := hp.pos
      have h := Nat.le_mul_of_pos_right v hpos
      omega
  let P' := P.subtype hPH
  let Q' := Q.subtype hQH
  let : Nontrivial (Sylow p H) := ⟨⟨P', Q', fun h => hne (Sylow.subtype_injective h)⟩⟩
  have hlo : 1 < Nat.card (Sylow p H) := Finite.one_lt_card
  have hpcount : p + 1 ≤ Nat.card (Sylow p H) := by
    have hh := card_sylow_modEq_one p H
    have dvd : p ∣ Nat.card (Sylow p H) - 1 := hh.symm.dvd'
    have h := Nat.le_of_dvd (show 0 < Nat.card (Sylow p H) - 1 by omega) dvd
    omega
  have hP' : Nat.card P' = u := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPH).toEquiv).trans (hP P).1
  have hlow := hpcount.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero P'.toSubgroup.index_ne_zero_of_finite) P'.card_dvd_index)
  have hmul := P'.card_mul_index
  rw [hP'] at hmul
  have hcard := (Nat.mul_le_mul_left u hlow).trans_eq hmul
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun ht => hHt (top_le_iff.mp (ht ▸ H.normalCore_le)))
  have hf := card_core_quotient_dvd_factorial H
  rw [← Subgroup.index_eq_card, hcore, Subgroup.index_bot, hG] at hf
  exact ⟨H, hHt, hf, (Nat.mul_le_mul_right H.index hcard).trans_eq (H.card_mul_index.trans hG),
    Nat.card (Sylow p H), P'.index, hlo, card_sylow_modEq_one p H, P'.card_dvd_index,
    by rw [hmul, H.card_mul_index, hG]⟩

/-- The shared subgroup has a proper normalizer containing at least p+1 Sylow subgroups. -/
theorem exists_small_index_of_shared_sylow_test {G : Type*} [Group G] [Finite G] [IsSimpleGroup G]
    {p a m n u v : ℕ} (hp : p.Prime) (hG : Nat.card G = n)
    (hn : n = p ^ a * m) (hm : ¬ p ∣ m) (hu : p ^ a = u) (hv : 1 < v)
    (hvu : v * p = u) (hmin : u.minFac = p) (hlt : u < n)
    (hc : ∀ c ∈ m.divisors, c ≡ 1 [MOD p] → c = 1 ∨ ¬ p ^ 2 ∣ c - 1)
    (ht : ∀ d ∈ u.divisors, d < u → d ≠ v → p ^ 2 ∣ u / d) :
    ∃ H : Subgroup G, H ≠ ⊤ ∧ n ∣ H.index.factorial ∧ (u * (p + 1)) * H.index ≤ n := by
  obtain ⟨H, hH, hf, hb, _⟩ := exists_small_index_and_sylow_count_of_shared_sylow_test
    hp hG hn hm hu hv hvu hmin hlt hc ht
  exact ⟨H, hH, hf, hb⟩

end Erdos1160
