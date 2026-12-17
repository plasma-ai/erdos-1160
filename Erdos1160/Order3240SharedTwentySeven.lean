module

public import Erdos1160.SylowCore
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.GroupAction.SubMulAction
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # An orbit of length three among forty Sylow three subgroups -/

@[expose] public section

open Finset MulAction

namespace Erdos1160

variable {G : Type*} [Group G] [Finite G]

/-- Two of forty Sylow three subgroups of order 81 intersect in order 27. -/
theorem order3240_shared_twenty_seven_of_forty_sylow_three [Fact (Nat.Prime 3)]
    (hP : ∀ P : Sylow 3 G, Nat.card P = 81) (hc : Nat.card (Sylow 3 G) = 40) :
    ∃ (P Q : Sylow 3 G), P ≠ Q ∧ Nat.card ↥((P : Subgroup G) ⊓ (Q : Subgroup G)) = 27 := by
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
    have hd : Nat.card R ∣ 81 := hP P ▸
      Subgroup.card_dvd_of_le (show R ≤ (P : Subgroup G) from inf_le_left)
    have htest : ∀ d : Fin 81, (d : ℕ) ∣ 81 → (d : ℕ) ≠ 27 →
        (d : ℕ) = 1 ∨ (d : ℕ) = 3 ∨ (d : ℕ) = 9 := by decide +kernel
    have hR : Nat.card R = 1 ∨ Nat.card R = 3 ∨ Nat.card R = 9 :=
      htest ⟨_, (Subgroup.card_lt_of_lt hlt).trans_eq (hP P)⟩ hd (h P Q.val hQ.symm)
    have hcard : Nat.card (stabilizer P Q) = Nat.card R := by
      rw [hstab]
      exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe
        (show R ≤ (P : Subgroup G) from inf_le_left)).toEquiv
    rw [← Subgroup.index_eq_card, Subgroup.index_eq_card_div, hP P, hcard]
    rcases hR with hr | hr | hr <;> rw [hr] <;> decide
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

end Erdos1160
