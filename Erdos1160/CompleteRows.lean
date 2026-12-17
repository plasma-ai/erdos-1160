module

public import Erdos1160.SimpleCharacterTest
import all Erdos1160.ExceptionalFusion
import all Erdos1160.PrimeDegreeBasics
import all Erdos1160.PrimeSylowNormalizerIncidence

/-!
# The complete degree congruences at a self-centralizing Sylow subgroup

The multiplicities of the restriction now sum to the degree itself.
Thus every degree prime to the Sylow order occurs in the rows.
-/

@[expose] public section

open Finset Subgroup Erdos1160.PairedPrime Erdos1160.SeedThirteen Erdos1160.SeedFifteen

namespace Erdos1160.CharacterRows

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]

local notation "R" => ZMod p

def CompleteRows {α : Type} [Fintype α] [DecidableEq α] (d : α → ℕ) (e : α)
    (p t : ℕ) : Prop :=
  ∃ (v : α → ℤ) (s h : ℤ) (D : ℕ) (E : Finset α),
    (s = 1 ∨ s = -1) ∧ v e = 1 ∧ e ∉ E ∧ E.card * t = p - 1 ∧
    (∀ z ∈ E, d z = D ∧ v z = h) ∧
    (∑ z, v z ^ 2) + 2 * s * h = t ∧
    (∑ z, (d z : ℤ) * v z) + (D : ℤ) * s = 0 ∧
    ∀ z, (p : ℤ) ∣ (d z : ℤ) - (v z - if z ∈ E then t * s else 0)

theorem complete_rows_of_self_centralizing [DecidableEq (Irr G)]
    (P : Sylow p G) (hP : Nat.card P = p) (hns : ¬ Group.IsSolvable G)
    (hC : Nat.card (centralizer (P : Set G)) = p) {t : ℕ}
    (hN : Nat.card (normalizer (P : Set G)) = p * t) :
    CompleteRows Irr.degreeNat (Irr.one : Irr G) p t := by
  classical
  obtain ⟨x, _, hx, U, hU, hone, hcard, hcent, hfus⟩ := prime_sylow_multipliers P hP
  let T (χ : Irr G) (a : R) := χ (x ^ a.val)
  have hpow : x ^ p = 1 := hx ▸ pow_orderOf_eq_one x
  choose m hm using fun χ : Irr G => exists_trace_restriction χ x hpow
  have hdegree (χ : Irr G) : χ.degreeNat = ∑ j, m χ j := by
    have h := hm χ 0
    simp only [ZMod.val_zero, pow_zero, phase_zero_right, mul_one, Irr.degreeNat_spec] at h
    exact_mod_cast h
  have hcol (a b : R) (ha : a ≠ 0) (hb : b ≠ 0) :
      ∑ χ, T χ a * starRingEnd ℂ (T χ b) =
        ∑ v ∈ U, if a = v * b then (p : ℂ) else 0 := by
    have h := Irr.second_orthogonality (x ^ a.val) (x ^ b.val)
    rw [hcent a ha, hC] at h
    have he : IsConj (x ^ a.val) (x ^ b.val) ↔ ∃ v ∈ U, a = v * b :=
      isConj_comm.trans (hfus b a hb ha)
    simp only [he] at h
    exact h.trans (column_sum U hb)
  have hid (a : R) (ha : a ≠ 0) : ∑ χ, (χ.degreeNat : ℂ) * T χ a = 0 := by
    have hne : x ^ a.val ≠ 1 := by
      intro h
      have hd := orderOf_dvd_iff_pow_eq_one.mpr h
      rw [hx] at hd
      apply ha
      rw [← ZMod.natCast_zmod_val a]
      exact (ZMod.natCast_eq_zero_iff a.val p).2 hd
    have hc : ¬ IsConj (x ^ a.val) 1 := fun h => hne (isConj_one_left.mp h)
    have h := Irr.second_orthogonality (x ^ a.val) 1
    simp only [ite_eq_right hc, Irr.degreeNat_spec, map_natCast] at h
    simpa only [T, mul_comm] using h
  have ht : U.card = t := by
    obtain ⟨he, _, _⟩ := order1680_prime_sylow_centralizer_arithmetic hns P hP
    rw [hC, hN, ← hcard] at he
    exact Nat.eq_of_mul_eq_mul_left (Fact.out : p.Prime).pos he
  let : Nonempty (Irr G) := ⟨Irr.one⟩
  rw [← ht]
  obtain ⟨v, s, h, D, E, hs, he, hE, hk, hfix, hn, hw, hmod⟩ :=
    exceptional_fusion U hU hone T m Irr.degreeNat Irr.degreeNat_pos hm hcol hid
      Irr.one (fun _ => Irr.one_apply _)
  refine ⟨v, s, h, D, E, hs, he, hE, hk, hfix, hn, hw, fun z => ?_⟩
  rw [hdegree]
  exact hmod z

def ForcesSelf (n p a t : ℕ) : Prop :=
  ∀ r ∈ socleFactoredDivisors a, primeSylowIncidenceConditions 10 n p r →
    ∀ b ∈ socleFactoredDivisors (p - 1), 1 < b → p * b ∣ n / r →
      n / r = p * b ∧ b = t ∨ ¬ characterChoice n p r b 1 0

instance (n p a t : ℕ) : Decidable (ForcesSelf n p a t) := by
  unfold ForcesSelf
  infer_instance

theorem complete_rows [DecidableEq (Irr G)] {n a t : ℕ}
    (hn : 2 < n) (h₂ : 2 ∣ n) (he : n = p * a) (hna : ¬ p ∣ a)
    (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G) (htest : ForcesSelf n p a t) :
    CompleteRows Irr.degreeNat (Irr.one : Irr G) p t := by
  classical
  let P : Sylow p G := default
  have hp : p.Prime := Fact.out
  obtain ⟨hP, hN, hr, hcond⟩ := actual_incidence_conditions 10 hn hG he hna hns P
  let r := Nat.card (Sylow p G)
  obtain ⟨b, c, ht, hdiv, hsize, hC, v, s, h, D, E, hs, hve, hne, hk, hE, hnorm, hw,
    _, _, _, _, _, _, hres⟩ :=
    prime_character_constraints hns P hP
  have hn' : n / r = c * (p * b) := by
    rw [← hN, hsize]
    ac_rfl
  have hpt : 0 < p * b := Nat.mul_pos hp.pos (by omega)
  have hval : n / r / (p * b) = c := by rw [hn', Nat.mul_div_cancel _ hpt]
  rw [hG] at hres
  have hb : b ∈ socleFactoredDivisors (p - 1) := by
    rw [socleFactoredDivisors_eq]
    exact Nat.mem_divisors.mpr ⟨hdiv, (Nat.sub_pos_of_lt hp.one_lt).ne'⟩
  have hd : p * b ∣ n / r := hn' ▸ dvd_mul_left _ _
  have hc : characterChoice n p r b 1 0 := by
    refine ⟨ht, hd, ?_⟩
    rw [hval]
    have hone : (Irr.one : Irr G).degreeNat = 1 := by
      have h : ((Irr.one : Irr G).degreeNat : ℂ) = 1 := by
        rw [← Irr.degreeNat_spec]
        exact Irr.one_apply _
      exact_mod_cast h
    refine characterSearch_of_rows hp ht Irr.degreeNat Irr.one hone ?_ ?_ v s h D 1 E hs hve hne
      hk (.inr (one_dvd _)) hE hnorm hw (hres 0 (.inl rfl))
    · intro z hz
      apply mem_degreeTable (by omega)
      rw [← hG]
      exact degree_bounds hns (hG ▸ h₂) z hz
    · rw [← hG]
      have hsum := Irr.sum_sq_degree (G := G)
      simp only [Irr.degreeNat_spec] at hsum
      exact_mod_cast hsum
  obtain ⟨heq, rfl⟩ := (htest r (by rwa [socleFactoredDivisors_eq]) hcond
    b hb ht hd).resolve_right (not_not.mpr hc)
  have hc1 : c = 1 := Nat.eq_of_mul_eq_mul_right hpt (hn'.symm.trans (heq.trans (one_mul _).symm))
  exact complete_rows_of_self_centralizing P hP hns (by rw [hC, hc1, mul_one]) (hN.trans heq)

end Erdos1160.CharacterRows
