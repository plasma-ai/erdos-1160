module

public import Erdos1160.PrimeResidualCertificateBase

@[expose] public section

open Finset

namespace Erdos1160.SeedThirteen

def primeRowsRetained : ℕ → List ℕ → Finset ℕ
  | _, [] => ∅
  | n, p :: ps => if p = 0 then insert n (primeRowsRetained (n + 1) ps) else
      primeRowsRetained (n + 1) ps

theorem mem_primeRowsRetained_of_check {ps : List ℕ} {n m : ℕ}
    (hc : primeRowsCheck n ps = true) (hr : m ∈ residual)
    (hlo : n ≤ m) (hhi : m < n + ps.length) : m ∈ primeRowsRetained n ps := by
  induction ps generalizing n with
  | nil => simp at hhi; omega
  | cons p ps ih =>
    simp only [List.length_cons] at hhi
    obtain ⟨_, hps⟩ := Bool.and_eq_true_iff.mp hc
    by_cases he : m = n
    · subst m
      have hz := primeRowsCheck_zero_of_residual (i := 0) hc (by simpa using hr)
      have hp : p = 0 := hz
      simp [primeRowsRetained, hp]
    · have hmem := ih hps (by omega) (by omega)
      by_cases hp : p = 0 <;> simp [primeRowsRetained, hp, hmem]

end Erdos1160.SeedThirteen
