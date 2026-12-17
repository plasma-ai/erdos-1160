module

public import Erdos1160.CentralMoments
public import Erdos1160.ForcedInverter
import all Erdos1160.PrimeDegreeBasics

/-! # Degree, trace and class square constraints on the same rows -/

@[expose] public section

open Finset Subgroup Erdos1160.PairedPrime

namespace Erdos1160.CharacterRows

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [Fintype G] [IsSimpleGroup G]

local notation "R" => ZMod p

/-- When the normalizer has even order, choose the inverting class.
In odd order, any involution class gives the required moment. -/
def ClassConstraint (n p t u j : ℕ) : Prop :=
  2 ∣ t → j = p ∧ t ∣ n / u ∧ (n / u) ^ 2 ≤ n

instance (n p t u j : ℕ) : Decidable (ClassConstraint n p t u j) := by
  unfold ClassConstraint
  infer_instance

def MomentRows {α : Type} [Fintype α] [DecidableEq α] (d : α → ℕ) (e : α)
    (n p t : ℕ) (keep : ℕ → Bool := fun _ => true) : Prop :=
  ∃ u ∈ n.divisors, p ∣ u ∧ 2 ∣ n / u ∧ keep u = true ∧
    ∃ j ∈ ({0, p} : Finset ℕ), ClassConstraint n p t u j ∧
    ∃ (f : α → ℤ), f e = 1 ∧ (∑ z, f z ^ 2) = ((n / u : ℕ) : ℤ) ∧
      (∀ z, z ≠ e → TraceAtInvolution 1 u (d z) (f z)) ∧
      ∃ (v : α → ℤ) (s h : ℤ) (D : ℕ) (E : Finset α) (V : ℤ),
        (s = 1 ∨ s = -1) ∧ v e = 1 ∧ e ∉ E ∧ E.card * t = p - 1 ∧
        (∀ z ∈ E, d z = D ∧ v z = h ∧ f z = V) ∧
        (∑ z, v z ^ 2) + 2 * s * h = t ∧
        (∑ z, (d z : ℤ) * v z) + (D : ℤ) * s = 0 ∧
        (∑ z, f z * v z) + V * s = 0 ∧
        (∑ z, momentWeight n (d z) (f z) * v z) + momentWeight n D V * s =
          ((j * (n / u) ^ 2 : ℕ) : ℤ) ∧
        ∀ z, (p : ℤ) ∣ (d z : ℤ) - (v z - if z ∈ E then t * s else 0)

theorem moment_rows_of_normalizer [DecidableEq (Irr G)] {n t : ℕ}
    (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G) (hp : 2 < p) (h₂ : 2 ∣ n)
    (hall : ∀ Q : Sylow p G, Nat.card Q = p ∧ Nat.card (centralizer (Q : Set G)) = p ∧
      Nat.card (normalizer (Q : Set G)) = p * t)
    (keep : ℕ → Bool)
    (hkeep : ∀ y : G, orderOf y = 2 → keep (Nat.card (ConjClasses.mk y).carrier)) :
    MomentRows Irr.degreeNat (Irr.one : Irr G) n p t keep := by
  classical
  let P : Sylow p G := default
  obtain ⟨hP, hC, hN⟩ := hall P
  obtain ⟨x, hxP, hx, U, hU, hone, hcard, hcent, hfus⟩ := prime_sylow_multipliers P hP
  obtain ⟨u, hu, hpu, hu₂, j, hj, htj, ⟨y, hy, hyu⟩, f, hf, hf₂, hftr, hlin, hsq⟩ :
      ∃ u ∈ n.divisors, p ∣ u ∧ 2 ∣ n / u ∧ ∃ j ∈ ({0, p} : Finset ℕ),
      ClassConstraint n p t u j ∧
      (∃ z : G, orderOf z = 2 ∧ Nat.card (ConjClasses.mk z).carrier = u) ∧
      ∃ f : Irr G → ℤ, f Irr.one = 1 ∧
        (∑ χ, f χ ^ 2) = ((n / u : ℕ) : ℤ) ∧
        (∀ χ, χ ≠ Irr.one → TraceAtInvolution 1 u χ.degreeNat (f χ)) ∧
        (∀ a : R, a ≠ 0 → ∑ χ, (f χ : ℂ) * χ (x ^ a.val) = 0) ∧
        (∀ a : R, a ≠ 0 →
          ∑ χ, (momentWeight n χ.degreeNat (f χ) : ℂ) * χ (x ^ a.val) =
            ((j * (n / u) ^ 2 : ℕ) : ℂ)) := by
    by_cases hev : 2 ∣ t
    · obtain ⟨u, hu, hpu, hu₂, hut, hub, h⟩ :=
        inverter_moments hp hns P (fun Q => (hall Q).1) (fun Q => (hall Q).2.1)
          (by rw [hN]; exact dvd_mul_of_dvd_right hev p) x hxP hx hcent
      rw [hG] at hu hu₂ hut hub h
      rw [hN, Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos] at hut
      exact ⟨u, hu, hpu, hu₂, p, by simp, fun _ => ⟨rfl, hut, hub⟩, h⟩
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (hG ▸ h₂)
    have hy₂ : 2 ∣ Nat.card (centralizer ({y} : Set G)) := by
      rw [← hy]
      exact (centralizer ({y} : Set G)).orderOf_dvd_natCard (mem_centralizer_singleton_iff.mpr rfl)
    obtain ⟨u, hu, hpu, hu₂, j, hj, _, h⟩ := central_moments hp hns P
      (fun Q => (hall Q).1) (fun Q => (hall Q).2.1) x hxP hx y hy hy₂
    rw [hG] at hu hu₂ h
    exact ⟨u, hu, hpu, hu₂, j, hj, fun h' => (hev h').elim, h⟩
  refine ⟨u, hu, hpu, hu₂, hyu ▸ hkeep y hy, j, hj, htj, f, hf, hf₂, hftr, ?_⟩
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
  obtain ⟨v, s, h, D, E, hs, he, hE, hk, hfix, hn, hw, hmod, hwts⟩ :=
    weighted_fusion U hU hone T m Irr.degreeNat Irr.degreeNat_pos hm hcol hid
      Irr.one (fun _ => Irr.one_apply _)
  obtain ⟨w, hwE⟩ := card_pos.mp (show 0 < E.card by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at hk
    omega)
  have htrace (z : Irr G) (hz : z ∈ E) :=
    hwts z hz f 0 (by simpa only [T, Int.cast_zero] using hlin)
  have hval (z : Irr G) (hz : z ∈ E) : f z = f w := by
    have h₁ := htrace z hz
    have h₂ := htrace w hwE
    rcases hs with rfl | rfl <;> linarith
  refine ⟨v, s, h, D, E, f w, hs, he, hE, hk, fun z hz =>
    ⟨(hfix z hz).1, (hfix z hz).2, hval z hz⟩, hn, hw, htrace w hwE, ?_, fun z => ?_⟩
  · have hq := hwts w hwE (fun z => momentWeight n z.degreeNat (f z))
      ((j * (n / u) ^ 2 : ℕ) : ℤ) (by simpa only [Int.cast_natCast, T] using hsq)
    rwa [(hfix w hwE).1] at hq
  · rw [hdegree]
    exact hmod z

theorem moment_rows [DecidableEq (Irr G)] {n a t d e : ℕ}
    (hG : Nat.card G = n) (hns : ¬ Group.IsSolvable G) (hp : 2 < p)
    (hn : 2 < n) (h₂ : 2 ∣ n) (he : n = p * a) (hna : ¬ p ∣ a)
    (htest : ForcedInverter n p a t d e) :
    MomentRows Irr.degreeNat (Irr.one : Irr G) n p t := by
  exact moment_rows_of_normalizer hG hns hp h₂
    (htest.normalizer hn h₂ he hna hG hns) (fun _ => true) (by intros; rfl)

end Erdos1160.CharacterRows
