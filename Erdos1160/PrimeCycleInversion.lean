module

public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

namespace Erdos1160

/-- Inverting a full cycle of prime length congruent to three modulo four is odd. -/
theorem sign_eq_neg_one_of_inverts_prime_cycle {α : Type*} [Fintype α] [DecidableEq α]
    {p : ℕ} (hp : p.Prime) (hcard : Fintype.card α = p) (hmod : p % 4 = 3)
    {τ h : Equiv.Perm α} (hτ : τ.IsCycleOn (Set.univ : Set α))
    (hconj : h * τ * h⁻¹ = τ⁻¹) : Equiv.Perm.sign h = -1 := by
  classical
  have hτf : τ.IsCycleOn ((Finset.univ : Finset α) : Set α) := by
    simpa only [Finset.coe_univ] using hτ
  have hs : SemiconjBy h τ τ⁻¹ := by
    change h * τ = τ⁻¹ * h
    calc
      _ = (h * τ * h⁻¹) * h := by simp [mul_assoc]
      _ = _ := by rw [hconj]
  have he (n : ℕ) (x : α) : h ((τ ^ n) x) = (τ ^ n)⁻¹ (h x) := by
    simpa only [Equiv.Perm.mul_apply, inv_pow] using
      DFunLike.congr_fun (hs.pow_right n).eq x
  have htwo : h ^ 2 = 1 := by
    ext x
    obtain ⟨n, -, hn⟩ := hτf.exists_pow_eq (Finset.mem_univ x) (Finset.mem_univ (h x))
    change h (h x) = x
    calc
      _ = h ((τ ^ n) x) := congrArg h hn.symm
      _ = (τ ^ n)⁻¹ ((τ ^ n) x) := by rw [he, hn]
      _ = _ := by simp
  have hunique {x y : α} (hx : h x = x) (hy : h y = y) : x = y := by
    obtain ⟨n, hnlt, hn⟩ := hτf.exists_pow_eq (Finset.mem_univ x) (Finset.mem_univ y)
    have hninv : (τ ^ n) x = (τ ^ n)⁻¹ x := by
      calc
        _ = h ((τ ^ n) x) := by rw [hn, hy]
        _ = _ := by rw [he, hx]
    have hfix : (τ ^ (n + n)) x = x := by
      rw [pow_add, Equiv.Perm.mul_apply, hninv]
      simp
    have hd : p ∣ n + n := by
      simpa only [Finset.card_univ, hcard] using
        (hτf.pow_apply_eq (Finset.mem_univ x)).mp hfix
    have hp2 : ¬ p ∣ 2 := fun hp2 => by
      have := Nat.le_of_dvd (by decide : 0 < 2) hp2
      omega
    rw [← two_mul] at hd
    have hnp : p ∣ n := (hp.dvd_mul.mp hd).resolve_left hp2
    have hnlt' : n < p := by simpa only [Finset.card_univ, hcard] using hnlt
    have hnzero : n = 0 := Nat.eq_zero_of_dvd_of_lt hnp hnlt'
    simpa only [hnzero, pow_zero, Equiv.Perm.one_apply] using hn
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnot : ¬ 2 ∣ Fintype.card α := by
    rw [hcard]
    omega
  obtain ⟨x, hx⟩ := Equiv.Perm.exists_fixed_point_of_prime (n := 1) hnot
    (by simpa only [pow_one] using htwo)
  have hfixed : Fintype.card (Function.fixedPoints h) = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨x, hx⟩, fun y => Subtype.ext (hunique y.property hx)⟩
  have hodd : Odd ((p - 1) / 2) := by rw [Nat.odd_iff]; omega
  rw [Equiv.Perm.sign_of_pow_two_eq_one htwo, hcard, hfixed, hodd.neg_one_pow]

end Erdos1160

/-- info: 'Erdos1160.sign_eq_neg_one_of_inverts_prime_cycle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sign_eq_neg_one_of_inverts_prime_cycle
