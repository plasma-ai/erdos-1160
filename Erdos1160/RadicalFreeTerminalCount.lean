module

public import Erdos1160.SocleProfileCount
public import Erdos1160.TerminalSylowMarking

import Erdos1160.AlternatingSimpleOuterCount
import Erdos1160.FourPrimeFactorSimpleOrders
import Erdos1160.NormalSylowTwoNilpotentComplementTail
import Mathlib.Data.Nat.Log

/-! # Terminal quotient counts from simple group models -/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160

open Finset

/-- Two generators bound the outer automorphism group of a nonabelian
simple group by the square of its order. -/
theorem simple_outer_le_square_of_generating_pair (S : FiniteGrp.{0})
    (hS : IsSimpleGroup S) (hNonabelian : ¬ IsMulCommutative S)
    (hPair : ∃ x y : S, Subgroup.closure {x, y} = ⊤) :
    Nat.card (OuterAutomorphismGroup S) ≤ Nat.card S ^ 2 := by
  classical
  let : IsSimpleGroup S := hS
  have hCenter : Subgroup.center S = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S)).resolve_right
      fun h => hNonabelian (Subgroup.center_eq_top_iff.mp h)
  obtain ⟨x, y, hxy⟩ := hPair
  let s : Finset S := {x, y}
  have hs : Subgroup.closure (s : Set S) = ⊤ := by simpa [s] using hxy
  have hcard : s.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
  exact card_outer_le_sq_of_center_eq_bot_of_rank_le_three hCenter
    ((Group.rank_le hs).trans (hcard.trans (by decide)))

/-- A catalogue with a family tag and three bounded parameters suffices
for the radical-free count. The four-factor census handles the orders below
the parameter estimate. -/
theorem gWith_radical_free_le_of_simple_catalogue {d : ℕ} (hd : 1 < d)
    (hPair : ∀ S : FiniteGrp.{0}, IsSimpleGroup S → ¬ IsMulCommutative S →
      ∃ x y : S, Subgroup.closure {x, y} = ⊤)
    (hCatalogue : ∀ s : ℕ, 5 ≤ s.primeFactorsList.length →
      ∃ F : Fin 64 × Fin (s + 1) × Fin (s + 1) × Fin (s + 1) → FiniteGrp.{0},
        ∀ G : FiniteGrp.{0}, Nat.card G = s → IsSimpleGroup G → ¬ IsMulCommutative G →
          ∃ i, Nonempty (G ≃* F i)) :
    gWith (fun G => solvableRadical G = ⊥) d ≤ d ^ (2 * d.primeFactorsList.length) := by
  apply gWith_radical_free_le_of_simple_type_census hd
    (fun S hs hn => simple_outer_le_square_of_generating_pair S hs hn (hPair S hs hn))
  apply simple_type_census_of_sextic_bound
  intro s hs
  obtain ⟨F, hF⟩ := hCatalogue s hs
  let I := Fin 64 × Fin (s + 1) × Fin (s + 1) × Fin (s + 1)
  let model (i : I) := cls (F i)
  let P (G : FiniteGrp.{0}) := IsSimpleGroup G ∧ ¬ IsMulCommutative G
  have hcover : classesWith P s ⊆ Set.range model := by
    rintro _ ⟨G, ⟨hG, hS, hn⟩, rfl⟩
    obtain ⟨i, ⟨e⟩⟩ := hF G hG hS hn
    exact ⟨i, (cls_eq_iff _ _).mpr ⟨e.symm⟩⟩
  have hs0 : 0 < s := by
    by_contra! h
    have he : s = 0 := by omega
    simp [he] at hs
  have hs32 : 32 ≤ s := calc
    32 = 2 ^ 5 := rfl
    _ ≤ 2 ^ s.primeFactorsList.length := Nat.pow_le_pow_right (by decide) hs
    _ ≤ s := two_pow_primeFactorsList_length_le hs0.ne'
  calc
    _ ≤ (Set.range model).ncard := Set.ncard_le_ncard hcover (Set.finite_range model)
    _ ≤ Nat.card I := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = 64 * (s + 1) ^ 3 := by simp only [I, Nat.card_prod, Nat.card_fin]; ring
    _ ≤ 64 * (2 * s) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 512 * s ^ 3 := by ring
    _ ≤ s ^ 3 * s ^ 3 := Nat.mul_le_mul_right _ (by
      exact (by decide : 512 ≤ 32 ^ 3).trans (Nat.pow_le_pow_left hs32 _))
    _ = s ^ 6 := (pow_add _ 3 3).symm

/-- A classification by bounded indices gives a quotient census. The models
only need to be finite when they represent an actual finite group. -/
theorem gWith_radical_free_le_of_bounded_simple_indices {I : Type*} {d : ℕ} (hd : 1 < d)
    (T : I → Type*) [∀ i, Group (T i)] (parameters : I → Fin 64 × ℕ × ℕ × ℕ)
    (hInjective : Function.Injective parameters)
    (hBound : ∀ i : I, 5 ≤ (Nat.card (T i)).primeFactorsList.length →
      (parameters i).2.1 ≤ Nat.card (T i) ∧ (parameters i).2.2.1 ≤ Nat.card (T i) ∧
        (parameters i).2.2.2 ≤ Nat.card (T i))
    (hClassification : ∀ S : FiniteGrp.{0}, IsSimpleGroup S → ¬ IsMulCommutative S →
      ∃ i, Nonempty (S ≃* T i))
    (hPair : ∀ S : FiniteGrp.{0}, IsSimpleGroup S → ¬ IsMulCommutative S →
      ∃ x y : S, Subgroup.closure {x, y} = ⊤) :
    gWith (fun G => solvableRadical G = ⊥) d ≤ d ^ (2 * d.primeFactorsList.length) := by
  classical
  apply gWith_radical_free_le_of_simple_catalogue hd hPair
  intro s hs
  let J := {i : I // ∃ G : FiniteGrp.{0}, Nat.card G = s ∧ Nonempty (G ≃* T i)}
  let B := Fin 64 × Fin (s + 1) × Fin (s + 1) × Fin (s + 1)
  let rep (i : J) : FiniteGrp.{0} := i.property.choose
  let e (i : J) : rep i ≃* T i.val := i.property.choose_spec.2.some
  have hsize (i : J) : Nat.card (T i.val) = s :=
    (Nat.card_congr (e i).toEquiv).symm.trans i.property.choose_spec.1
  have hparams (i : J) :
      (parameters i.val).2.1 ≤ s ∧ (parameters i.val).2.2.1 ≤ s ∧
        (parameters i.val).2.2.2 ≤ s := by
    simpa only [hsize i] using hBound i.val (by simpa only [hsize i] using hs)
  let code (i : J) : B :=
    ⟨(parameters i.val).1, ⟨(parameters i.val).2.1, Nat.lt_succ_of_le (hparams i).1⟩,
      ⟨(parameters i.val).2.2.1, Nat.lt_succ_of_le (hparams i).2.1⟩,
      ⟨(parameters i.val).2.2.2, Nat.lt_succ_of_le (hparams i).2.2⟩⟩
  have hinj : Function.Injective code := by
    intro i j hij
    apply Subtype.ext
    apply hInjective
    exact congrArg (fun v : B => (v.1, v.2.1.val, v.2.2.1.val, v.2.2.2.val)) hij
  let defaultModel (_ : B) := FiniteGrp.of Unit
  refine ⟨Function.extend code rep defaultModel, ?_⟩
  intro G hG hS hn
  obtain ⟨k, ⟨u⟩⟩ := hClassification G hS hn
  let i : J := ⟨k, G, hG, ⟨u⟩⟩
  refine ⟨code i, ?_⟩
  rw [hinj.extend_apply]
  exact ⟨u.trans (e i).symm⟩

/-- A regular permutation action gives a quadratic census for a terminal
quotient whenever its order and prime multiplicity fit the comparison budget. -/
theorem gWith_radical_free_le_two_pow_of_terminal_budget {d m : ℕ}
    (hbudget : (d.log2 + 1) * d * d.primeFactorsList.length ≤ (m + 1) ^ 2) :
    gWith (fun G => solvableRadical G = ⊥) d ≤ 2 ^ ((m + 1) ^ 2) := by
  calc
    _ ≤ d.factorial ^ d.primeFactorsList.length := gWith_le_regular_perm_tuples _ d
    _ ≤ (d ^ d) ^ d.primeFactorsList.length :=
      Nat.pow_le_pow_left (Nat.factorial_le_pow d) _
    _ ≤ ((2 ^ (d.log2 + 1)) ^ d) ^ d.primeFactorsList.length :=
      Nat.pow_le_pow_left (Nat.pow_le_pow_left (Nat.lt_log2_self (n := d)).le _) _
    _ = 2 ^ ((d.log2 + 1) * d * d.primeFactorsList.length) := by
      simp only [← pow_mul, Nat.mul_assoc]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hbudget

/-- The small terminal-quotient count also pays for the marks from the
prescribed Sylow groups of the original order. -/
theorem card_marked_radical_free_terminal_le_of_budget {n d m : ℕ}
    {P : n.primeFactors → Type*} [∀ p, Group (P p)] [∀ p, Finite (P p)]
    (hP : ∀ p : n.primeFactors, Nat.card (P p) = (p : ℕ) ^ n.factorization p)
    (hn : 0 < n) (hnm : n ≤ 2 ^ m) (hdn : d ≤ n)
    (hbudget : (d.log2 + 1) * d * d.primeFactorsList.length ≤ (m + 1) ^ 2) :
    Nat.card (GroupWithMarksClass (fun G => solvableRadical G = ⊥) d P) ≤
      2 ^ (2 * (m + 1) ^ 2) := by
  have hlen := (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    ((two_pow_primeFactorsList_length_le hn.ne').trans hnm)
  have hexp : (m + 1) ^ 2 + m * m ≤ 2 * (m + 1) ^ 2 := by
    have hm := Nat.pow_le_pow_left (Nat.le_succ m) 2
    nlinarith
  calc
    _ ≤ gWith (fun G => solvableRadical G = ⊥) d * d ^ n.primeFactorsList.length :=
      (finite_and_card_groupWithMarksClass_le _ hP).2
    _ ≤ 2 ^ ((m + 1) ^ 2) * (2 ^ m) ^ m :=
      Nat.mul_le_mul (gWith_radical_free_le_two_pow_of_terminal_budget hbudget)
        ((Nat.pow_le_pow_left (hdn.trans hnm) _).trans (Nat.pow_le_pow_right (Nat.two_pow_pos _) hlen))
    _ = 2 ^ ((m + 1) ^ 2 + m * m) := by simp only [← pow_mul, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hexp

/-- A uniform radical-free census gives a quadratic cost for the marked
terminal quotient of any group at or below the comparison order. -/
theorem finite_and_card_marked_radical_free_terminal_le_of_census
    {I : Type*} [Fintype I] {n d m : ℕ} {P : I → Type*}
    [∀ i, Group (P i)] [∀ i, Finite (P i)]
    (prime : I → ℕ) (hprime : Function.Injective prime) (hp : ∀ i, (prime i).Prime)
    (hP : ∀ i, Nat.card (P i) = (prime i) ^ n.factorization (prime i))
    (hd : 0 < d) (hdn : d ≤ n) (hnm : n ≤ 2 ^ m)
    (hcount : gWith (fun G => solvableRadical G = ⊥) d ≤ d ^ (2 * d.primeFactorsList.length)) :
    Finite (GroupWithMarksClass (fun G => solvableRadical G = ⊥) d P) ∧
      Nat.card (GroupWithMarksClass (fun G => solvableRadical G = ⊥) d P) ≤ 2 ^ (3 * m ^ 2) := by
  have hlen {a : ℕ} (ha : 0 < a) (ham : a ≤ 2 ^ m) : a.primeFactorsList.length ≤ m :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
      ((two_pow_primeFactorsList_length_le ha.ne').trans ham)
  have hld := hlen hd (hdn.trans hnm)
  have hln := hlen (hd.trans_le hdn) hnm
  obtain ⟨hfin, hmarks⟩ := finite_and_card_groupWithMarksClass_le_of_injective_index
    (fun G => solvableRadical G = ⊥) prime hprime hp hP
  refine ⟨hfin, ?_⟩
  calc
    _ ≤ gWith (fun G => solvableRadical G = ⊥) d * d ^ n.primeFactorsList.length := hmarks
    _ ≤ d ^ (2 * d.primeFactorsList.length) * d ^ n.primeFactorsList.length :=
      Nat.mul_le_mul_right _ hcount
    _ = d ^ (2 * d.primeFactorsList.length + n.primeFactorsList.length) := (pow_add _ _ _).symm
    _ ≤ (2 ^ m) ^ (2 * m + m) :=
      (Nat.pow_le_pow_left (hdn.trans hnm) _).trans
        (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega))
    _ = 2 ^ (3 * m ^ 2) := by rw [← pow_mul]; congr 1; ring

/-- The radical-free census bound with marks indexed by the primes of the
original group order. -/
theorem card_marked_radical_free_terminal_le_of_census {n d m : ℕ}
    {P : n.primeFactors → Type*} [∀ p, Group (P p)] [∀ p, Finite (P p)]
    (hP : ∀ p : n.primeFactors, Nat.card (P p) = (p : ℕ) ^ n.factorization p)
    (hd : 0 < d) (hdn : d ≤ n) (hnm : n ≤ 2 ^ m)
    (hcount : gWith (fun G => solvableRadical G = ⊥) d ≤ d ^ (2 * d.primeFactorsList.length)) :
    Nat.card (GroupWithMarksClass (fun G => solvableRadical G = ⊥) d P) ≤ 2 ^ (3 * m ^ 2) :=
  (finite_and_card_marked_radical_free_terminal_le_of_census Subtype.val Subtype.val_injective
    (fun p => Nat.prime_of_mem_primeFactors p.property) hP hd hdn hnm hcount).2

end Erdos1160

/-- info: 'Erdos1160.gWith_radical_free_le_of_simple_catalogue' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_radical_free_le_of_simple_catalogue

/-- info: 'Erdos1160.gWith_radical_free_le_of_bounded_simple_indices' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_radical_free_le_of_bounded_simple_indices

/-- info: 'Erdos1160.gWith_radical_free_le_two_pow_of_terminal_budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.gWith_radical_free_le_two_pow_of_terminal_budget

/-- info: 'Erdos1160.card_marked_radical_free_terminal_le_of_budget' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_marked_radical_free_terminal_le_of_budget

/-- info: 'Erdos1160.card_marked_radical_free_terminal_le_of_census' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.card_marked_radical_free_terminal_le_of_census

/-- info: 'Erdos1160.finite_and_card_marked_radical_free_terminal_le_of_census' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.finite_and_card_marked_radical_free_terminal_le_of_census
