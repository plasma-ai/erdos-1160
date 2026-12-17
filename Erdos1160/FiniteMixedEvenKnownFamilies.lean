module

public import Erdos1160.FiniteNormalPrime
public import Erdos1160.FifteenTail
public import Erdos1160.SmallPrimeTail
public import Erdos1160.SolvableNineFifteenTail

/-!
# Mixed even orders after the verified small odd-part counts
-/

@[expose] public section

open Finset

namespace Erdos1160

/-- The units of the mixed-even allowance used by the known odd-part counts. -/
def finiteMixedEvenCoveredNumerator (m : ℕ) : ℕ :=
  (if 98 ≤ m then 16 else 0) + (if 132 ≤ m then 32 else 0) + (if 243 ≤ m then 16 else 0)

/-- The mixed-even classes left after the normal-prime and known odd-part counts. -/
def FiniteMixedEvenUncoveredClass (m n : ℕ) (G : FiniteGrp.{0}) : Prop :=
  ¬ ((oddPart n).Prime ∧ HasNormalPrime (oddPart n) G) ∧
    ¬ ((98 ≤ m ∧ oddPart n ∈ ({9, 15} : Finset ℕ) ∧ Group.IsSolvable G) ∨
      (132 ≤ m ∧ oddPart n ∈ ({9, 15} : Finset ℕ) ∧ ¬ Group.IsSolvable G) ∨
      (243 ≤ m ∧ oddPart n ∈ ({5, 7, 11, 13} : Finset ℕ)))

/-- The residual budget at a single exponent after the known counts. -/
def FiniteMixedEvenUncoveredAt (m : ℕ) : Prop :=
  128 * (∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1,
    gWith (FiniteMixedEvenUncoveredClass m n) n) ≤
    (finiteMixedEvenNumerator m - finiteMixedEvenCoveredNumerator m) * g (2 ^ m)

private theorem finiteMixedEvenCoveredNumerator_le (m : ℕ) :
    finiteMixedEvenCoveredNumerator m ≤ finiteMixedEvenNumerator m := by
  unfold finiteMixedEvenCoveredNumerator finiteMixedEvenNumerator
  split_ifs <;> omega

private theorem gWith_le_add_of_cover (n : ℕ) {P Q R : FiniteGrp.{0} → Prop}
    (h : ∀ G, P G → Q G ∨ R G) : gWith P n ≤ gWith Q n + gWith R n := by
  have hcover : classesWith P n ⊆ classesWith Q n ∪ classesWith R n := by
    rintro _ ⟨G, ⟨hG, hp⟩, rfl⟩
    rcases h G hp with hq | hr
    · exact Or.inl ⟨G, ⟨hG, hq⟩, rfl⟩
    · exact Or.inr ⟨G, ⟨hG, hr⟩, rfl⟩
  exact (Set.ncard_le_ncard hcover ((classesWith_finite Q n).union
    (classesWith_finite R n))).trans (Set.ncard_union_le _ _)

private theorem sum_gWith_order_condition (s : Finset ℕ) (P : ℕ → Prop) [DecidablePred P]
    (Q : FiniteGrp.{0} → Prop) :
    (∑ n ∈ s, gWith (fun G => P n ∧ Q G) n) = ∑ n ∈ s with P n, gWith Q n := by
  rw [sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases hp : P n
  · simp [hp]
  · simp [hp, gWith]

private theorem finite_mixed_even_known_budget {m T B L : ℕ} (P : ℕ → Prop) [DecidablePred P]
    (f : ℕ → ℕ) (hL : L * B = 128)
    (hbound : T ≤ m → B * (∑ n ∈ Ico 1 (2 ^ m) with P n, f n) ≤ g (2 ^ m)) :
    128 * (∑ n ∈ (Ico 1 (2 ^ m)).filter (fun n => Even n ∧ oddPart n ≠ 1) with
      T ≤ m ∧ P n, f n) ≤ (if T ≤ m then L else 0) * g (2 ^ m) := by
  by_cases hT : T ≤ m
  · have hsub : ((Ico 1 (2 ^ m)).filter (fun n => Even n ∧ oddPart n ≠ 1)).filter
        (fun n => T ≤ m ∧ P n) ⊆ (Ico 1 (2 ^ m)).filter P := by
      intro n hn
      obtain ⟨hn, _, hP⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨(mem_filter.mp hn).1, hP⟩
    rw [ite_eq_left hT, ← hL, mul_assoc]
    exact Nat.mul_le_mul_left L ((Nat.mul_le_mul_left B (sum_le_sum_of_subset hsub)).trans (hbound hT))
  · simp [hT]

/-- The known small odd-part counts restore the original residual budget at
each exponent where those counts apply. -/
theorem finiteMixedEvenResidualAt_of_uncovered {m : ℕ} (hpower : PowerUpperBound 56 16)
    (huncovered : FiniteMixedEvenUncoveredAt m) :
    128 * (∑ n ∈ Ico 1 (2 ^ m) with Even n ∧ oddPart n ≠ 1,
      gWith (fun G => ¬ ((oddPart n).Prime ∧ HasNormalPrime (oddPart n) G)) n) ≤
      finiteMixedEvenNumerator m * g (2 ^ m) := by
  classical
  let s := (Ico 1 (2 ^ m)).filter (fun n => Even n ∧ oddPart n ≠ 1)
  let P (n : ℕ) (G : FiniteGrp.{0}) := ¬ ((oddPart n).Prime ∧ HasNormalPrime (oddPart n) G)
  let A (n : ℕ) := 98 ≤ m ∧ oddPart n ∈ ({9, 15} : Finset ℕ)
  let B (n : ℕ) := 132 ≤ m ∧ oddPart n ∈ ({9, 15} : Finset ℕ)
  let D (n : ℕ) := 243 ≤ m ∧ oddPart n ∈ ({5, 7, 11, 13} : Finset ℕ)
  let f (G : FiniteGrp.{0}) := Group.IsSolvable G
  let F (G : FiniteGrp.{0}) := ¬ Group.IsSolvable G
  let U := ∑ n ∈ s, gWith (FiniteMixedEvenUncoveredClass m n) n
  let X := ∑ n ∈ s with A n, gWith f n
  let Y := ∑ n ∈ s with B n, gWith F n
  let Z := ∑ n ∈ s with D n, g n
  have hterm (n : ℕ) : gWith (P n) n ≤ gWith (FiniteMixedEvenUncoveredClass m n) n +
      gWith (fun G => A n ∧ f G) n + gWith (fun G => B n ∧ F G) n +
        gWith (fun _ => D n ∧ True) n := by
    let R (G : FiniteGrp.{0}) := B n ∧ F G ∨ D n ∧ True
    let Q (G : FiniteGrp.{0}) := A n ∧ f G ∨ R G
    have h₁ := gWith_le_add_of_cover n (P := P n) (Q := FiniteMixedEvenUncoveredClass m n)
      (R := Q) (fun G hG => by
        by_cases hQ : Q G
        · exact Or.inr hQ
        · exact Or.inl ⟨hG, by simpa only [Q, R, A, B, D, f, F, and_true, and_assoc] using hQ⟩)
    have h₂ := gWith_le_add_of_cover n (P := Q) (Q := fun G => A n ∧ f G)
      (R := R) (fun _ h => h)
    have h₃ := gWith_le_add_of_cover n (P := R) (Q := fun G => B n ∧ F G)
      (R := fun _ => D n ∧ True) (fun _ h => h)
    omega
  have hg (n : ℕ) : gWith (fun _ => True) n = g n := by simp [gWith, g]
  have hsum : (∑ n ∈ s, gWith (P n) n) ≤ U + X + Y + Z := by
    have h := sum_le_sum fun n (_ : n ∈ s) => hterm n
    simpa only [sum_add_distrib, sum_gWith_order_condition, hg, U, X, Y, Z] using h
  have hX : 128 * X ≤ (if 98 ≤ m then 16 else 0) * g (2 ^ m) := by
    apply finite_mixed_even_known_budget (m := m) (T := 98) (B := 8) (L := 16)
      (fun n => oddPart n ∈ ({9, 15} : Finset ℕ)) (gWith f) (by decide)
    intro hm
    exact solvableNineFifteenBound_of_powerUpperBound hpower m
      ((by decide : solvableNineFifteenKernelWeightCutoff 56 16 25 ≤ 98).trans hm)
  have hY : 128 * Y ≤ (if 132 ≤ m then 32 else 0) * g (2 ^ m) := by
    apply finite_mixed_even_known_budget (m := m) (T := 132) (B := 4) (L := 32)
      (fun n => oddPart n ∈ ({9, 15} : Finset ℕ)) (gWith F) (by decide)
    intro hm
    exact nonsolvableNineFifteenBound_of_powerUpperBound hpower m
      ((by decide : max (56 + 6) (max 132 (16 + 7)) ≤ 132).trans hm)
  have hZ : 128 * Z ≤ (if 243 ≤ m then 16 else 0) * g (2 ^ m) := by
    apply finite_mixed_even_known_budget (m := m) (T := 243) (B := 8) (L := 16)
      (fun n => oddPart n ∈ ({5, 7, 11, 13} : Finset ℕ)) g (by decide)
    intro hm
    exact smallPrimeOddPartBound_of_powerUpperBound hpower m
      ((by decide : smallPrimeTailCutoff 56 16 ≤ 243).trans hm)
  have hU : 128 * U ≤ (finiteMixedEvenNumerator m - finiteMixedEvenCoveredNumerator m) * g (2 ^ m) :=
    huncovered
  have hnumerator := congrArg (fun n => n * g (2 ^ m))
    (Nat.sub_add_cancel (finiteMixedEvenCoveredNumerator_le m))
  simp only [finiteMixedEvenCoveredNumerator, Nat.add_mul] at hnumerator
  simp only [finiteMixedEvenCoveredNumerator] at hU
  change 128 * (∑ n ∈ s, gWith (P n) n) ≤ finiteMixedEvenNumerator m * g (2 ^ m)
  omega

/-- A finite estimate for only the uncovered classes implies the original
mixed-even residual bound across the finite range. -/
theorem finiteMixedEvenResidualBound_of_uncovered (hpower : PowerUpperBound 56 16)
    (huncovered : ∀ m, 49 ≤ m → m ≤ 330 → FiniteMixedEvenUncoveredAt m) :
    FiniteMixedEvenResidualBound := fun m hm hm' =>
  finiteMixedEvenResidualAt_of_uncovered hpower (huncovered m hm hm')

end Erdos1160

/-- info: 'Erdos1160.finiteMixedEvenResidualBound_of_uncovered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finiteMixedEvenResidualBound_of_uncovered
