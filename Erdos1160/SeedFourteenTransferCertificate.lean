module

public import Erdos1160.SeedFourteenPrimeTransferEnvelope
import Mathlib.Data.List.Sublists

@[expose] public section

open Finset

namespace Erdos1160.SeedFourteen

structure TransferRow where
  order : ℕ
  prime : ℕ
  bound : ℕ

namespace TransferRow

def cofactor (r : TransferRow) : ℕ := r.order / r.prime

def charge (r : TransferRow) : ℕ := (r.cofactor + r.bound) * precedingCofactorCap r.cofactor

def linearFactor (p q e : ℕ) : ℕ :=
  (range (e + 1)).sup fun d => p ^ padicValNat p ((range d).prod fun i => q ^ d - q ^ i)

def linearBound (p m : ℕ) : ℕ :=
  let fs := m.primeFactorsList
  ∏ q ∈ fs.toFinset, linearFactor p q (fs.count q)

private theorem linearBound_eq {p : ℕ} (hp : p.Prime) (m : ℕ) :
    linearBound p m = ∏ q ∈ m.primeFactors, sylowLinearBound p q (m.factorization q) := by
  simp only [linearBound, Nat.toFinset_factors, Nat.primeFactorsList_count_eq, linearFactor,
    sylowLinearBound, Nat.factorization_def _ hp]

def checkControl (p m : ℕ) : Bool :=
  p == 2 || m.primeFactorsList.sublists.all fun fs =>
    let d := fs.prod
    decide (d ≡ 1 [MOD p] → d = 1 ∨ (p * (m / d)).Coprime (p - 1))

private theorem control_of_check {p m : ℕ} (hm : 0 < m) (hc : checkControl p m = true)
    (d : Fin (m + 1)) (hd : d.val ∣ m) (hmod : d.val ≡ 1 [MOD p]) :
    d.val = 1 ∨ (p * (m / d.val)).Coprime (p - 1) := by
  rcases Bool.or_eq_true_iff.mp hc with hp | ha
  · have hp' : p = 2 := by simpa using hp
    subst p
    exact Or.inr (by simp)
  have hd0 : d.val ≠ 0 := fun he => hm.ne' (by simpa [he] using hd)
  have hmem := List.mem_sublists.mpr (Nat.primeFactorsList_sublist_of_dvd hd hm.ne')
  have h := of_decide_eq_true (List.all_eq_true.mp ha _ hmem)
  rw [Nat.prod_primeFactorsList hd0] at h
  exact h hmod

def check (r : TransferRow) : Bool :=
  decide (r.order = r.prime * r.cofactor ∧ r.prime.Prime ∧ 0 < r.cofactor ∧ r.cofactor < 8192 ∧ r.cofactor ≠ 4096 ∧
    r.prime.Coprime r.cofactor ∧ 0 < r.bound ∧ linearBound r.prime r.cofactor ≤ r.bound) &&
    checkControl r.prime r.cofactor

theorem count_le (r : TransferRow) (hc : r.check = true)
    (hprev : (∑ n ∈ SeedThirteen.residual, g n) ≤ 9626303488418783419313522042) :
    g r.order ≤ r.charge := by
  obtain ⟨ht, hctl⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨heq, hp, hm, hhi, hne, hcop, hb, hlin⟩ := of_decide_eq_true ht
  rw [heq]
  exact g_prime_mul_le_precedingCofactorCap hp hm hhi hne hcop (control_of_check hm hctl) hb
    ((linearBound_eq hp r.cofactor).symm ▸ hlin) hprev

end TransferRow

def transferOrders (rows : List TransferRow) : Finset ℕ := (rows.map TransferRow.order).toFinset

def transferCost (rows : List TransferRow) : ℕ := (rows.map TransferRow.charge).sum

theorem sum_transferOrders_le {rows : List TransferRow} (hc : rows.all TransferRow.check = true)
    (hprev : (∑ n ∈ SeedThirteen.residual, g n) ≤ 9626303488418783419313522042) :
    (∑ n ∈ transferOrders rows, g n) ≤ transferCost rows := by
  induction rows with
  | nil => simp [transferOrders, transferCost]
  | cons r rs ih =>
    obtain ⟨hr, hrs⟩ := Bool.and_eq_true_iff.mp hc
    have hi := ih hrs
    have h₁ := r.count_le hr hprev
    simp only [transferOrders, transferCost, List.map_cons, List.toFinset_cons, List.sum_cons]
    change (∑ n ∈ insert r.order (transferOrders rs), g n) ≤ r.charge + transferCost rs
    by_cases hm : r.order ∈ transferOrders rs
    · rw [insert_eq_of_mem hm]
      omega
    · rw [sum_insert hm]
      exact Nat.add_le_add h₁ hi

end Erdos1160.SeedFourteen
