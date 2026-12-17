module

public import Erdos1160.PrimeCentralGeneratorTuple
import Mathlib.Data.List.OfFn
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Ordered words for triangular generators
-/

@[expose] public section

open Subgroup

namespace Erdos1160.PrimePresentation

variable {G H : Type*} [Group G] [Group H]

/-- An ordered word on a prefix of the generating tuple, with exponents below p. -/
def prefixWord {p n k : ℕ} (x : Fin n → G) (hk : k ≤ n) (d : Fin k → Fin p) : G :=
  (List.ofFn fun j : Fin k => x (Fin.castLE hk j) ^ (d j).val).prod

theorem prefixWord_succ {p n k : ℕ} (x : Fin n → G) (hk : k + 1 ≤ n)
    (d : Fin (k + 1) → Fin p) :
    prefixWord x hk d = prefixWord x (Nat.le_of_succ_le hk) (fun j => d j.castSucc) *
      x ⟨k, hk⟩ ^ (d (Fin.last k)).val := by
  rw [prefixWord, List.ofFn_succ', List.prod_concat]
  rfl

theorem map_prefixWord {p n k : ℕ} (f : G →* H) (x : Fin n → G) (hk : k ≤ n)
    (d : Fin k → Fin p) : f (prefixWord x hk d) = prefixWord (f ∘ x) hk d := by
  rw [prefixWord, prefixWord, map_list_prod, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext j
  exact map_pow f _ _

theorem prefixWord_mem {p n k : ℕ} (x : Fin n → G) (hk : k ≤ n) (d : Fin k → Fin p) :
    prefixWord x hk d ∈ generatorPrefix x k := by
  induction k with
  | zero => simp [prefixWord, generatorPrefix]
  | succ k ih =>
    rw [prefixWord_succ]
    exact (generatorPrefix x (k + 1)).mul_mem
      (generatorPrefix_mono x (Nat.le_succ k) (ih (Nat.le_of_succ_le hk) _))
      ((generatorPrefix x (k + 1)).pow_mem (mem_generatorPrefix x ⟨k, hk⟩ (Nat.lt_succ_self k)) _)

theorem TriangularTuple.exists_prefixWord [Finite G] {p n k : ℕ} (hp : 0 < p)
    (t : TriangularTuple p n G) (hk : k ≤ n) {g : G}
    (hg : g ∈ generatorPrefix t.generator k) :
    ∃ d : Fin k → Fin p, g = prefixWord t.generator hk d := by
  induction k generalizing g with
  | zero =>
    have hg1 : g = 1 := by simpa [generatorPrefix] using hg
    exact ⟨Fin.elim0, by simp [prefixWord, hg1]⟩
  | succ k ih =>
    let j : Fin n := ⟨k, hk⟩
    rw [generatorPrefix_succ t.generator j] at hg
    obtain ⟨s, i, hs⟩ := exists_mul_pow_of_mem_closure_insert hp _ _
      (mem_normalizer_generatorPrefix t.generator j fun a b h =>
        generatorPrefix_mono t.generator (Nat.le_of_lt h) (t.comm_mem a b h)) (t.pow_mem j) hg
    obtain ⟨d, he⟩ := ih (Nat.le_of_succ_le hk) s.property
    refine ⟨Fin.snoc d i, ?_⟩
    rw [prefixWord_succ]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact hs.trans (congrArg (fun z => z * t.generator j ^ i.val) he)

end Erdos1160.PrimePresentation

/-- info: 'Erdos1160.PrimePresentation.TriangularTuple.exists_prefixWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.PrimePresentation.TriangularTuple.exists_prefixWord
