module

public import Erdos1160.SylowCore
public import Mathlib.GroupTheory.Subgroup.Simple

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.IndexNormal

/-!
# Index-ten subgroups in simple groups of order 1080

Forty Sylow three subgroups force an intersection of order nine:
otherwise the thirty-nine points outside one Sylow subgroup would
split into orbits of sizes divisible by nine.
-/

@[expose] public section

open Finset MulAction

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

private theorem order1080_simple_index_ge_six [IsSimpleGroup G] (hG : Nat.card G = 1080)
    (H : Subgroup G) (hH : H ≠ ⊤) : 6 ≤ H.index := by
  by_contra! h
  have hcore := (IsSimpleGroup.eq_bot_or_eq_top_of_normal H.normalCore).resolve_right
    (fun ht => hH (top_le_iff.mp (ht ▸ H.normalCore_le)))
  have hd := card_core_quotient_dvd_factorial H
  rw [← Subgroup.index_eq_card, hcore, Subgroup.index_bot, hG] at hd
  exact (by decide : ¬ 1080 ∣ Nat.factorial 5)
    (hd.trans (Nat.factorial_dvd_factorial (by omega : H.index ≤ 5)))

private theorem order1080_shared_nine_of_forty_sylow_three [Fact (Nat.Prime 3)]
    (hP : ∀ P : Sylow 3 G, Nat.card P = 27) (hc : Nat.card (Sylow 3 G) = 40) :
    ∃ (P Q : Sylow 3 G), P ≠ Q ∧ Nat.card ↥((P : Subgroup G) ⊓ (Q : Subgroup G)) = 9 := by
  classical
  by_contra! h
  let P : Sylow 3 G := default
  let s : Set (Sylow 3 G) := {P}
  let A : SubMulAction P (Sylow 3 G) :=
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
  have hdiv (Q : A) : 9 ∣ Nat.card (P ⧸ stabilizer P Q) := by
    let R := (P : Subgroup G) ⊓ (Q.val : Subgroup G)
    have hQ : (Q.val : Sylow 3 G) ≠ P := Q.property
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
    have hd : Nat.card R ∣ 27 := hP P ▸
      Subgroup.card_dvd_of_le (show R ≤ (P : Subgroup G) from inf_le_left)
    have htest : ∀ d : Fin 27, (d : ℕ) ∣ 27 → (d : ℕ) ≠ 9 →
        (d : ℕ) = 1 ∨ (d : ℕ) = 3 := by decide +kernel
    have hR : Nat.card R = 1 ∨ Nat.card R = 3 :=
      htest ⟨_, (Subgroup.card_lt_of_lt hlt).trans_eq (hP P)⟩ hd (h P Q.val hQ.symm)
    have hcard : Nat.card (stabilizer P Q) = Nat.card R := by
      rw [hstab]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe
        (show R ≤ (P : Subgroup G) from inf_le_left)).toEquiv
    rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, hP P, hcard]
    rcases hR with hr | hr
    · rw [hr]
      decide
    · rw [hr]
  let D := Quotient (orbitRel P A)
  let : Fintype D := Fintype.ofFinite D
  let e := selfEquivSigmaOrbitsQuotientStabilizer P A
  have h9 : 9 ∣ Nat.card A := by
    rw [Nat.card_congr e, Nat.card_sigma]
    exact Finset.dvd_sum fun d _ => hdiv d.out
  have ha := Set.ncard_add_ncard_compl s
  rw [show s.ncard = 1 from Set.ncard_singleton P] at ha
  change 1 + Nat.card A = Nat.card (Sylow 3 G) at ha
  rw [hc] at ha
  have h39 : Nat.card A = 39 := by omega
  exact (by decide : ¬ 9 ∣ 39) (h39 ▸ h9)

private theorem order1080_index_ten_of_shared_nine [IsSimpleGroup G] [Fact (Nat.Prime 3)]
    (hG : Nat.card G = 1080) (hP : ∀ P : Sylow 3 G, Nat.card P = 27)
    (P Q : Sylow 3 G) (hne : P ≠ Q)
    (hR : Nat.card ↥((P : Subgroup G) ⊓ (Q : Subgroup G)) = 9) :
    ∃ H : Subgroup G, H.index = 10 := by
  let R := (P : Subgroup G) ⊓ (Q : Subgroup G)
  let H := Subgroup.normalizer (R : Set G)
  have hle (T : Sylow 3 G) (hRT : R ≤ T) : (T : Subgroup G) ≤ H := by
    let U := R.subgroupOf (T : Subgroup G)
    have hU : Nat.card U = 9 := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hRT).toEquiv).trans hR
    have h := U.card_mul_index
    rw [hU, hP T] at h
    have hidx : U.index = (Nat.card T).minFac := by
      rw [hP T, show Nat.minFac 27 = 3 by decide +kernel]
      omega
    exact (Subgroup.normal_subgroupOf_iff_le_normalizer hRT).mp
      (Subgroup.normal_of_index_eq_minFac_card hidx)
  have hPH := hle P inf_le_left
  have hQH := hle Q inf_le_right
  have hHt : H ≠ ⊤ := by
    intro he
    let : R.Normal := Subgroup.normalizer_eq_top_iff.mp he
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal R with hb | ht
    · change Nat.card R = 9 at hR
      rw [hb, Subgroup.card_bot] at hR
      omega
    · change Nat.card R = 9 at hR
      rw [ht, Subgroup.card_top, hG] at hR
      omega
  have hHi := order1080_simple_index_ge_six hG H hHt
  let P' := P.subtype hPH
  let Q' := Q.subtype hQH
  let : Nontrivial (Sylow 3 H) := ⟨⟨P', Q', fun h => hne (Sylow.subtype_injective h)⟩⟩
  have hlo : 1 < Nat.card (Sylow 3 H) := Finite.one_lt_card
  have hP' : Nat.card P' = 27 :=
    (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hPH).toEquiv).trans (hP P)
  have hprod := P'.card_mul_index
  rw [hP'] at hprod
  have hHprod := H.card_mul_index
  rw [hG] at hHprod
  have hHcard : Nat.card H ≤ 180 := by
    have hb := Nat.mul_le_mul_left (Nat.card H) hHi
    rw [hHprod] at hb
    omega
  have hidx : P'.index ≤ 6 := by omega
  have hd := P'.card_dvd_index
  have hidx0 : P'.index ≠ 0 := (P' : Subgroup H).index_ne_zero_of_finite
  have hmod := card_sylow_modEq_one 3 H
  change Nat.card (Sylow 3 H) % 3 = 1 % 3 at hmod
  have hcount : Nat.card (Sylow 3 H) = 4 := by
    have hb := Nat.le_of_dvd (Nat.pos_of_ne_zero hidx0) hd
    omega
  have hd4 : 4 ∣ P'.index := hcount ▸ hd
  have hidx4 : P'.index = 4 := by omega
  have hH108 : Nat.card H = 108 := by omega
  rw [hH108] at hHprod
  exact ⟨H, by omega⟩

/-- Every simple group of order 1080 has a subgroup of index ten. -/
theorem order1080_simple_exists_index_ten [IsSimpleGroup G] (hG : Nat.card G = 1080) :
    ∃ H : Subgroup G, H.index = 10 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let P : Sylow 3 G := default
  have hP (Q : Sylow 3 G) : Nat.card Q = 27 ∧ Q.index = 40 :=
    sylow_card_index_of_card_eq_prime_pow_mul Q (a := 3) (k := 40) hG (by decide)
  have hd : Nat.card (Sylow 3 G) ∣ 40 := (hP P).2 ▸ P.card_dvd_index
  have htest : ∀ d : Fin 41, (d : ℕ) ∣ 40 → (d : ℕ) ≡ 1 [MOD 3] →
      (d : ℕ) = 1 ∨ (d : ℕ) = 4 ∨ (d : ℕ) = 10 ∨ (d : ℕ) = 40 := by decide +kernel
  have hc : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 ∨
      Nat.card (Sylow 3 G) = 10 ∨ Nat.card (Sylow 3 G) = 40 :=
    htest ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (card_sylow_modEq_one 3 G)
  rcases hc with hc | hc | hc | hc
  · let : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp hc.le
    let : (P : Subgroup G).Normal := P.normal_of_subsingleton
    have hp := (hP P).1
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (P : Subgroup G) with he | he
    · rw [he, Subgroup.card_bot] at hp
      omega
    · rw [he, Subgroup.card_top, hG] at hp
      omega
  · let H := Subgroup.normalizer (P : Set G)
    have hi : H.index = 4 := P.card_eq_index_normalizer.symm.trans hc
    have hHt : H ≠ ⊤ := by
      intro he
      rw [he, Subgroup.index_top] at hi
      omega
    have := order1080_simple_index_ge_six hG H hHt
    omega
  · exact ⟨Subgroup.normalizer (P : Set G), P.card_eq_index_normalizer.symm.trans hc⟩
  · obtain ⟨Q, R, hn, hR⟩ := order1080_shared_nine_of_forty_sylow_three (fun Q => (hP Q).1) hc
    exact order1080_index_ten_of_shared_nine hG (fun Q => (hP Q).1) Q R hn hR

end Erdos1160

/-- info: 'Erdos1160.order1080_simple_exists_index_ten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order1080_simple_exists_index_ten
