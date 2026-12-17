module

public import Erdos1160.PrimeCofactor

/-!
# Checking the Sylow congruence for normal prime-order subgroups
-/

@[expose] public section

namespace Erdos1160

/-- Check that no divisor of the cofactor greater than one is congruent to one modulo the prime. -/
def sylowPrimeCountCheck (p m : ℕ) : Bool :=
  (List.range (m / p)).all fun i => !(decide (((i + 1) * p + 1) ∣ m))

/-- A positive cofactor with a successful check has only one possible Sylow count. -/
theorem unique_sylow_count_of_check {p m d : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hc : sylowPrimeCountCheck p m = true) (hd : d ∣ m) (he : d ≡ 1 [MOD p]) : d = 1 := by
  by_contra hne
  change d % p = 1 % p at he
  have hr : d % p = 1 := he.trans (Nat.mod_eq_of_lt hp.one_lt)
  have hsum := Nat.mod_add_div d p
  rw [hr] at hsum
  have hq : 0 < d / p := Nat.pos_of_ne_zero fun h =>
    hne (by simpa only [h, mul_zero, add_zero] using hsum.symm)
  let i := d / p - 1
  have hi : i < m / p :=
    (Nat.sub_lt hq (by decide)).trans_le (Nat.div_le_div_right (Nat.le_of_dvd hm hd))
  have hdi : (i + 1) * p + 1 = d := by
    rw [show i + 1 = d / p by dsimp [i]; omega]
    simpa only [Nat.add_comm, Nat.mul_comm] using hsum
  have hn := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  simp only [hdi, decide_eq_true hd, Bool.not_true, Bool.false_eq_true] at hn

end Erdos1160
