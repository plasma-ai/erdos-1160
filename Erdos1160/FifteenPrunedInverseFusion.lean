module

public import Erdos1160.PairedPrimeDegreeGraph
public import Erdos1160.PrimeSylowNormalizerIncidence
import Mathlib.Data.Finset.NatDivisors
import all Erdos1160.PrimeSylowNormalizerIncidence
import Erdos1160.CyclicSylowInverseFusion

/-! # Successive exclusions of character degrees in the inverse-fusion graph -/

@[expose] public section

open Finset
namespace Erdos1160.SeedFifteen

open scoped Pointwise in
private noncomputable def inverseDivisors (n : ℕ) : Finset ℕ :=
  (n.primeFactorsList.map Nat.divisors).prod

private theorem inverseDivisors_eq (n : ℕ) (hn : n ≠ 0) : inverseDivisors n = n.divisors := by
  rw [inverseDivisors, ← List.nat_divisors_prod, Nat.prod_primeFactorsList hn]

private noncomputable def inverseDegreeStarts (n : ℕ) : Finset ℕ :=
  (inverseDivisors n).filter fun a => 2 ≤ a ∧ a + 1 ∣ n

/-- Retain degrees that can receive an incoming edge or satisfy the source congruence. -/
private noncomputable def inverseSourceDegrees (p k : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.filter fun a => a - 1 ∈ S ∨ ∃ v ∈ Icc 1 k, (p : ℤ) ∣ (a : ℤ) + 2 * v

private theorem false_of_pruned_inverse_degrees {n p k : ℕ} {S X : Finset ℕ} {α : Type*}
    (g : PairedPrime.DegreeGraph n p k α) (hn : n ≠ 0)
    (hsole : inverseSourceDegrees p k (inverseSourceDegrees p k (inverseDegreeStarts n)) ⊆ S)
    (hgap : ∀ a ∈ S, ∀ b ∈ S, a + 1 ≠ b)
    (hforce : ∀ a ∈ S, ∀ v ∈ Icc 1 k, (p : ℤ) ∣ (a : ℤ) + 2 * (v : ℕ) → v ∈ X)
    (hzero : 0 ∈ X) (hadd : ∀ a ∈ X, ∀ b ∈ X, a + b ≤ k → a + b ∈ X)
    (hnot : k ∉ X) : False := by
  classical
  let outdeg (x : α) := (univ.filter fun i : Fin k => g.left i = x).card
  have hout (i : Fin k) : outdeg (g.left i) ∈ Icc 1 k := by
    apply mem_Icc.mpr
    refine ⟨card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩, ?_⟩
    simpa [outdeg] using (card_le_card (filter_subset (fun j : Fin k => g.left j = g.left i) univ))
  have hnoin (x : α) (hx : ∀ j, g.right j ≠ x) : (p : ℤ) ∣ (g.degree x : ℤ) + 2 * (outdeg x : ℤ) := by
    simpa [outdeg, hx] using g.congruence x
  have hinit (i : Fin k) : g.degree (g.left i) ∈ inverseDegreeStarts n :=
    mem_filter.mpr ⟨inverseDivisors_eq n hn ▸ Nat.mem_divisors.mpr ⟨g.degree_dvd _, hn⟩,
      g.min_degree _, by rw [← g.step i]; exact g.degree_dvd _⟩
  have hprune {S : Finset ℕ} (hS : ∀ i, g.degree (g.left i) ∈ S) (i : Fin k) :
      g.degree (g.left i) ∈ inverseSourceDegrees p k S := by
    apply mem_filter.mpr
    refine ⟨hS i, ?_⟩
    by_cases h : ∃ j, g.right j = g.left i
    · obtain ⟨j, hj⟩ := h
      have hstep := g.step j
      rw [hj] at hstep
      left
      rw [show g.degree (g.left i) - 1 = g.degree (g.left j) by omega]
      exact hS j
    · exact Or.inr ⟨outdeg (g.left i), hout i, hnoin _ (fun j hj => h ⟨j, hj⟩)⟩
  have hs (i : Fin k) : g.degree (g.left i) ∈ S := hsole (hprune (hprune hinit) i)
  have hf (i : Fin k) : outdeg (g.left i) ∈ X := by
    apply hforce _ (hs i) _ (hout i)
    apply hnoin
    intro j hj
    exact hgap _ (hs j) _ (hs i) ((g.step j).symm.trans (congrArg g.degree hj))
  have hsum (U : Finset α) : (∀ x ∈ U, outdeg x ∈ X) →
      (∑ x ∈ U, outdeg x) ≤ k → (∑ x ∈ U, outdeg x) ∈ X := by
    induction U using Finset.induction_on with
    | empty =>
      intro _ _
      simpa only [sum_empty] using hzero
    | @insert x U hx ih =>
      intro hw
      rw [sum_insert hx]
      intro h
      exact hadd _ (hw x (mem_insert_self ..)) _
        (ih (fun y hy => hw y (mem_insert_of_mem hy)) (by omega)) h
  have heq : k = ∑ x ∈ univ.image g.left, outdeg x := calc
    k = (univ : Finset (Fin k)).card := by simp
    _ = _ := card_eq_sum_card_image g.left univ
  apply hnot
  rw [heq]
  exact hsum _ (fun x hx => by
    obtain ⟨i, _, rfl⟩ := mem_image.mp hx
    exact hf i) heq.ge

private theorem pruned_inverse_simple_zero {n p k a cutoff : ℕ} {S X : Finset ℕ}
    (hp : p.Prime) (hp2 : 2 < p) (hpk : p = 2 * k + 1)
    (hn : 2 < n) (h2 : 2 ∣ n) (he : n = p * a) (hna : ¬ p ∣ a)
    (ht : ∀ r ∈ inverseDivisors a, primeSylowIncidenceConditions cutoff n p r → n / r = 2 * p)
    (hsole : inverseSourceDegrees p k (inverseSourceDegrees p k (inverseDegreeStarts n)) ⊆ S)
    (hgap : ∀ a ∈ S, ∀ b ∈ S, a + 1 ≠ b)
    (hforce : ∀ a ∈ S, ∀ v ∈ Icc 1 k, (p : ℤ) ∣ (a : ℤ) + 2 * (v : ℕ) → v ∈ X)
    (hzero : 0 ∈ X) (hadd : ∀ a ∈ X, ∀ b ∈ X, a + b ≤ k → a + b ∈ X)
    (hnot : k ∉ X) : gWith (fun G => IsSimpleGroup G) n = 0 := by
  change (classesWith (fun G => IsSimpleGroup G) n).ncard = 0
  rw [Set.ncard_eq_zero (classesWith_finite _ _)]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨G, ⟨hG, hi⟩, rfl⟩
  let : IsSimpleGroup G := hi
  let : Fact p.Prime := ⟨hp⟩
  let : Fintype G := Fintype.ofFinite G
  have hns : ¬ Group.IsSolvable G := by
    intro h
    let : IsMulCommutative G := isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h)
    have hd := (Nat.dvd_prime (IsSimpleGroup.prime_card (α := G))).mp (hG ▸ h2)
    rw [hG] at hd
    omega
  let P : Sylow p G := default
  obtain ⟨hP, hN, hr, hcond⟩ := actual_incidence_conditions cutoff hn hG he hna hns P
  obtain ⟨x, hx, hcent, hfusion⟩ := exists_generator_with_inverse_sylow_fusion hns P hP
    (hN.trans (ht _ (inverseDivisors_eq a (by intro h; simp [h] at he; omega) ▸ hr) hcond))
  obtain ⟨g⟩ := PairedPrime.exists_degreeGraph hp2 hpk hG x hx hcent hfusion
  exact false_of_pruned_inverse_degrees g (by omega) hsole hgap hforce hzero hadd hnot

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Five edges cannot be partitioned into source fibers of sizes three and four. -/
theorem gWith_order24948_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 24948 = 0 :=
  pruned_inverse_simple_zero (n := 24948) (p := 11) (k := 5) (a := 2268) (cutoff := 12)
    (S := {3, 27}) (X := {0, 3, 4})
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Every source fiber would have size seven, while the graph has eight edges. -/
theorem gWith_order31824_simple_eq_zero : gWith (fun G => IsSimpleGroup G) 31824 = 0 :=
  pruned_inverse_simple_zero (n := 31824) (p := 17) (k := 8) (a := 1872) (cutoff := 3)
    (S := {3}) (X := {0, 7})
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide)

end Erdos1160.SeedFifteen

/-- info: 'Erdos1160.SeedFifteen.gWith_order24948_simple_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFifteen.gWith_order24948_simple_eq_zero

/-- info: 'Erdos1160.SeedFifteen.gWith_order31824_simple_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.SeedFifteen.gWith_order31824_simple_eq_zero
