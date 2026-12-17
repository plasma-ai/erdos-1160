module

public import Erdos1160.PairedPrimeCharacterRows
public import Erdos1160.PairedPrimeTraceRestriction

@[expose] public section

open Finset

namespace Erdos1160.PairedPrime

variable {p k : ℕ} [Fact p.Prime]

def rep (p : ℕ) {k : ℕ} (i : Fin k) : ZMod p := (i.val + 1 : ℕ)

private def signedRep (p k : ℕ) : Option (Fin k ⊕ Fin k) → ZMod p
  | none => 0
  | some (.inl i) => rep p i
  | some (.inr i) => -rep p i

private theorem covers_nonzero (hpk : p = 2 * k + 1) (a : ZMod p) (ha : a ≠ 0) :
    ∃ i : Fin k, a = rep p i ∨ a = -rep p i := by
  have low (b : ZMod p) (hb : b ≠ 0) (hle : b.val ≤ k) : ∃ i : Fin k, b = rep p i := by
    have hpos := (ZMod.val_ne_zero b).2 hb
    let i : Fin k := ⟨b.val - 1, by omega⟩
    have hi : i.val + 1 = b.val := by dsimp [i]; omega
    exact ⟨i, by rw [rep, hi, ZMod.natCast_zmod_val]⟩
  by_cases hle : a.val ≤ k
  · obtain ⟨i, hi⟩ := low a ha hle
    exact ⟨i, Or.inl hi⟩
  · let : NeZero a := ⟨ha⟩
    have hneg : (-a).val ≤ k := by rw [ZMod.val_neg_of_ne_zero]; omega
    obtain ⟨i, hi⟩ := low (-a) (neg_ne_zero.mpr ha) hneg
    exact ⟨i, Or.inr (by simpa using congrArg Neg.neg hi)⟩

private theorem sum_paired (hpk : p = 2 * k + 1) (m : ZMod p → ℕ)
    (hsym : ∀ t, m (-t) = m t) : ∑ j, m j = m 0 + 2 * ∑ i : Fin k, m (rep p i) := by
  have hb : Function.Bijective (signedRep p k) := by
    apply (Fintype.bijective_iff_surjective_and_card _).2
    constructor
    · intro a
      by_cases ha : a = 0
      · exact ⟨none, ha.symm⟩
      obtain ⟨i, hi | hi⟩ := covers_nonzero hpk a ha
      · exact ⟨some (.inl i), hi.symm⟩
      · exact ⟨some (.inr i), hi.symm⟩
    · simp [Fintype.card_option, Fintype.card_sum, ZMod.card, hpk, two_mul]
  let e := Equiv.ofBijective (signedRep p k) hb
  have h := e.sum_comp m
  change (∑ s, m (signedRep p k s)) = ∑ j, m j at h
  rw [← h, Fintype.sum_option, Fintype.sum_sum_type]
  simp [signedRep, hsym, two_mul]

/-- An order, prime and edge obstruction rule out a simple group with these power classes. -/
theorem false_of_power_fusion {n : ℕ} (c : DegreeEdgeObstruction n p k)
    (hp : 2 < p) (hpk : p = 2 * k + 1)
    {G : Type*} [Group G] [Fintype G] [IsSimpleGroup G] (hG : Nat.card G = n)
    (x : G) (horder : orderOf x = p)
    (hcent : ∀ a : ZMod p, a ≠ 0 →
      Nat.card (Subgroup.centralizer ({x ^ a.val} : Set G)) = p)
    (hfusion : ∀ a b : ZMod p, a ≠ 0 → b ≠ 0 →
      (IsConj (x ^ a.val) (x ^ b.val) ↔ b = a ∨ b = -a)) : False := by
  classical
  obtain ⟨m, hm, hsym, hrows⟩ := representation_columns hp x horder hcent hfusion
  have hx : x ≠ 1 := by
    intro he
    rw [he, orderOf_one] at horder
    omega
  have hrep (i : Fin k) : rep p i ≠ 0 := by
    change ((i.val + 1 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by have := i.isLt; omega)
  apply c.false_of_cyclic_restriction_rows hpk hG x hx (fun χ => m χ 0)
    (fun i χ => m χ (rep p i))
  · intro χ
    have h := hm χ 0
    simp only [ZMod.val_zero, pow_zero, phase_zero_right, mul_one, Irr.degreeNat_spec] at h
    have hd : χ.degreeNat = ∑ j, m χ j := by exact_mod_cast h
    exact hd.trans (sum_paired hpk (m χ) (hsym χ))
  · intro χ h
    have hzero (j : ZMod p) (hj : j ≠ 0) : m χ j = 0 := by
      obtain ⟨i, hi | hi⟩ := covers_nonzero hpk j hj
      · rw [hi, h i]
      · rw [hi, hsym, h i]
    have heval := hm χ 1
    have hsingle : ∑ j, (m χ j : ℂ) * phase j 1 = (m χ 0 : ℂ) * phase (0 : ZMod p) 1 := by
      apply sum_eq_single 0
      · intro j _ hj
        simp [hzero j hj]
      · simp
    have hone : (1 : ZMod p).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
    simpa only [hone, pow_one, hsingle, phase_zero_left, mul_one] using heval
  · exact fun i => (hrows (rep p i) (hrep i)).1
  · exact fun i => (hrows (rep p i) (hrep i)).2

end Erdos1160.PairedPrime
