module

public import Erdos1160.MomentSearch

/-!
# Two involution classes on one set of character degrees

At each solution of the degree equations, test both the class that
inverts a Sylow subgroup and a class whose centralizer contains a
Sylow two-subgroup. The traces can differ between the two columns.
-/

@[expose] public section

open Finset Erdos1160.SeedThirteen

namespace Erdos1160.CharacterRows

def centralClassSearch (n p t m : ℕ) (l : MomentList) : Bool :=
  decide (∃ u ∈ socleFactoredDivisors n, p ∣ u ∧ m ∣ n / u ∧
    ∃ k ∈ ({0, p} : Finset ℕ), (k ≠ 0 → t ∣ n / u) ∧
      traceSearch n u l (((n / u : ℕ) : ℤ) - 1) (-1) (((k * (n / u) ^ 2 : ℕ) : ℤ) - n) = true)

def jointSearch (n p t m : ℕ) (A : Finset (ℤ × ℕ)) :
    ℕ → ℕ → ℤ → ℤ → MomentList → Bool
  | 0, _, r, w, l => decide (r = 0 ∧ w = 0 ∧ classSearch n p t (fun _ => true) l = true ∧
      centralClassSearch n p t m l = true)
  | fuel + 1, lo, r, w, l =>
    if r = 0 then decide (w = 0 ∧ classSearch n p t (fun _ => true) l = true ∧
      centralClassSearch n p t m l = true)
    else decide (∃ z ∈ A, lo ≤ z.2 ∧ z.1 ^ 2 ≤ r ∧
      jointSearch n p t m A fuel z.2 (r - z.1 ^ 2) (w - z.2 * z.1) ((z.2, z.1, 1) :: l) = true)

variable {α : Type} {A : Finset (ℤ × ℕ)} {n p t m u k : ℕ} {l : MomentList}

def ColumnFits (n u k : ℕ) (v : α → ℤ) (d : α → ℕ) (f : α → ℤ) (S : Finset α)
    (l : MomentList) : Prop :=
  (∀ z ∈ S, TraceAtInvolution 1 u (d z) (f z)) ∧
    (∑ z ∈ S, f z ^ 2) ≤ ((n / u : ℕ) : ℤ) - 1 ∧
    traceSearch n u l (((n / u : ℕ) : ℤ) - 1 - ∑ z ∈ S, f z ^ 2)
      (-1 - ∑ z ∈ S, f z * v z)
      (((k * (n / u) ^ 2 : ℕ) : ℤ) - n - ∑ z ∈ S, momentWeight n (d z) (f z) * v z) = true

theorem ColumnFits.erase [DecidableEq α] {v f : α → ℤ} {d : α → ℕ} {S : Finset α}
    (h : ColumnFits n u k v d f S l) {z : α} (hz : z ∈ S) :
    ColumnFits n u k v d f (S.erase z) ((d z, v z, 1) :: l) := by
  obtain ⟨htr, hB, h⟩ := h
  refine ⟨fun i hi => htr i (mem_of_mem_erase hi), ?_, ?_⟩
  · rw [sum_erase_eq_sub hz]
    linarith [sq_nonneg (f z)]
  apply traceSearch_cons (htr z hz)
  · rw [sum_erase_eq_sub hz]
    simpa only [Nat.cast_one, one_mul] using (by omega :
      f z ^ 2 ≤ ((n / u : ℕ) : ℤ) - 1 - (∑ i ∈ S, f i ^ 2 - f z ^ 2))
  · have hsub (x y z : ℤ) : x - (y - z) - z = x - y := by omega
    simp only [sum_erase_eq_sub hz, Nat.cast_one, one_mul, hsub]
    exact h

theorem ColumnFits.support [Fintype α] [DecidableEq α] (v : α → ℤ) (d : α → ℕ)
    (f : α → ℤ) (e : α) (hd : d e = 1) (hv : v e = 1) (hf : f e = 1)
    (hB : ∑ i, f i ^ 2 = ((n / u : ℕ) : ℤ))
    (htr : ∀ i, i ≠ e → TraceAtInvolution 1 u (d i) (f i))
    (hL : ∑ i, f i * v i = 0)
    (hZ : ∑ i, momentWeight n (d i) (f i) * v i = ((k * (n / u) ^ 2 : ℕ) : ℤ)) :
    ColumnFits n u k v d f ((univ.erase e).filter fun i => v i ≠ 0) [] := by
  let S := univ.erase e
  let T := S.filter fun i => v i ≠ 0
  have hs (F : α → ℤ) : ∑ z ∈ T, F z * v z = (∑ z, F z * v z) - F e := by
    have h : ∑ z ∈ T, F z * v z = ∑ z ∈ S, F z * v z :=
      sum_subset (filter_subset _ _) fun z hz h => by
        rw [show v z = 0 by simpa [T, hz] using h, mul_zero]
    rw [h, sum_erase_eq_sub (mem_univ e), hv, mul_one]
  have hle : ∑ i ∈ T, f i ^ 2 ≤ ((n / u : ℕ) : ℤ) - 1 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
      sq_nonneg (f i)) ?_
    rw [sum_erase_eq_sub (mem_univ e), hB, hf, one_pow]
  refine ⟨fun i hi => htr i (mem_erase.mp (mem_filter.mp hi).1).1, hle, ?_⟩
  rw [hs f, hs (fun i => momentWeight n (d i) (f i)), hL, hZ, hd, hf,
    show momentWeight n 1 1 = (n : ℤ) by simp [momentWeight], traceSearch, decide_eq_true_eq]
  exact ⟨sub_nonneg.mpr hle, by omega, sub_self _⟩

theorem jointSearch_of_support {a b : ℕ} (v : α → ℤ) (d : α → ℕ) (f g : α → ℤ)
    (ha : a ∈ n.divisors) (hpa : p ∣ a) (ha₂ : 2 ∣ n / a)
    (hat : t ∣ n / a) (hab : (n / a) ^ 2 ≤ n)
    (hb : b ∈ n.divisors) (hpb : p ∣ b) (hbm : m ∣ n / b)
    (hk : k ∈ ({0, p} : Finset ℕ)) (hbt : k ≠ 0 → t ∣ n / b)
    (S : Finset α) (hA : ∀ z ∈ S, (v z, d z) ∈ A) (hv : ∀ z ∈ S, v z ≠ 0)
    (fuel lo : ℕ) (hl : ∀ z ∈ S, lo ≤ d z) (hf : ∑ z ∈ S, v z ^ 2 ≤ (fuel : ℤ))
    (h₁ : ColumnFits n a p v d f S l) (h₂ : ColumnFits n b k v d g S l) :
    jointSearch n p t m A fuel lo (∑ i ∈ S, v i ^ 2) (∑ i ∈ S, (d i : ℤ) * v i) l = true := by
  classical
  have finish (fuel lo : ℕ) (l : MomentList)
      (h₁ : ColumnFits n a p v d f ∅ l) (h₂ : ColumnFits n b k v d g ∅ l) :
      jointSearch n p t m A fuel lo 0 0 l = true := by
    have hfirst : classSearch n p t (fun _ => true) l = true := by
      rw [classSearch, decide_eq_true_eq, socleFactoredDivisors_eq]
      exact ⟨a, ha, hpa, ha₂, rfl, p, by simp, fun _ => ⟨rfl, hat, hab⟩,
        by simpa using h₁.2.2⟩
    have hsecond : centralClassSearch n p t m l = true := by
      rw [centralClassSearch, decide_eq_true_eq, socleFactoredDivisors_eq]
      exact ⟨b, hb, hpb, hbm, k, hk, hbt, by simpa using h₂.2.2⟩
    cases fuel <;> simp [jointSearch, hfirst, hsecond]
  induction fuel generalizing S lo l with
  | zero =>
    have hempty : S = ∅ := by
      by_contra! h
      obtain ⟨z, hz⟩ := h
      have hh := single_le_sum (fun i _ => sq_nonneg (v i)) hz
      have := sq_pos_of_ne_zero (hv _ hz)
      omega
    subst S
    simpa using finish 0 lo l h₁ h₂
  | succ fuel ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simpa using finish (fuel + 1) lo l h₁ h₂
    obtain ⟨z, hz, hmin⟩ := exists_min_image S d hs
    have hsq := single_le_sum (fun i _ => sq_nonneg (v i)) hz
    have hp := sq_pos_of_ne_zero (hv z hz)
    rw [jointSearch, ite_eq_right (by omega : ∑ z ∈ S, v z ^ 2 ≠ 0), decide_eq_true_eq]
    refine ⟨(v z, d z), hA z hz, hl z hz, hsq, ?_⟩
    dsimp only
    rw [← sum_erase_eq_sub hz, ← sum_erase_eq_sub hz]
    refine ih (S.erase z) (fun i hi => hA i (mem_of_mem_erase hi))
      (fun i hi => hv i (mem_of_mem_erase hi)) (d z) (fun i hi => hmin i (mem_of_mem_erase hi))
      ?_ (h₁.erase hz) (h₂.erase hz)
    rw [sum_erase_eq_sub hz]
    omega

end Erdos1160.CharacterRows
