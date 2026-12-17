module

public import Erdos1160.PrimePrefixWords
public import Erdos1160.Classes
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

/-!
# Counting triangular presentations of prime-power groups
-/

@[expose] public section

open CategoryTheory Subgroup
open scoped BigOperators commutatorElement

namespace Erdos1160.PrimePresentation

/-- The power and commutator words for the generator at position j. -/
abbrev GeneratorCode (p j : ℕ) :=
  (Fin j → Fin p) × ((i : Fin j) → Fin i.val → Fin p)

/-- The collection of power and commutator words for all generators. -/
abbrev GroupCode (p n : ℕ) := (j : Fin n) → GeneratorCode p j.val

private theorem sum_fin_val (n : ℕ) : (∑ j : Fin n, j.val) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Nat.choose_succ_succ]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.choose_one_right, add_comm]

private theorem sum_fin_choose_two (n : ℕ) :
    (∑ j : Fin n, (j.val + 1).choose 2) = (n + 1).choose 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    exact (Nat.add_comm _ _).trans (Nat.choose_succ_succ (n + 1) 2).symm

private theorem card_generatorCode (p j : ℕ) :
    Fintype.card (GeneratorCode p j) = p ^ (j + 1).choose 2 := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_pi]
  simp only [Fintype.card_fun, Fintype.card_fin, Finset.prod_pow_eq_pow_sum, sum_fin_val, ← pow_add]
  rw [Nat.choose_succ_succ, Nat.choose_one_right]

private theorem card_groupCode (p n : ℕ) :
    Nat.card (GroupCode p n) = p ^ (n + 1).choose 3 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  simp only [card_generatorCode, Finset.prod_pow_eq_pow_sum, sum_fin_choose_two]

variable {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
variable {p n : ℕ}

private def Realizes (t : TriangularTuple p n G) (c : GroupCode p n) : Prop :=
  (∀ j, t.generator j ^ p = prefixWord t.generator j.isLt.le (c j).1) ∧
    (∀ (j : Fin n) (i : Fin j.val),
      ⁅t.generator j, t.generator (Fin.castLE j.isLt.le i)⁆ =
        prefixWord t.generator (i.isLt.le.trans j.isLt.le) ((c j).2 i))

private theorem exists_code (hp : 0 < p) (t : TriangularTuple p n G) :
    ∃ c, Realizes t c := by
  classical
  choose powers hpowers using fun j : Fin n =>
    t.exists_prefixWord hp j.isLt.le (t.pow_mem j)
  choose comms hcomms using fun (j : Fin n) (i : Fin j.val) =>
    t.exists_prefixWord hp (i.isLt.le.trans j.isLt.le)
      (t.comm_mem j (Fin.castLE j.isLt.le i) i.isLt)
  exact ⟨fun j => (powers j, comms j), hpowers, hcomms⟩

private theorem mulEquiv_of_realizes (hp : 0 < p) (hG : Nat.card G = p ^ n)
    (hH : Nat.card H = p ^ n) (t : TriangularTuple p n G) (u : TriangularTuple p n H)
    (c : GroupCode p n) (ht : Realizes t c) (hu : Realizes u c) : Nonempty (G ≃* H) := by
  let v (i : Fin n) := (t.generator i, u.generator i)
  have hword {k : ℕ} (hk : k ≤ n) (d : Fin k → Fin p) :
      prefixWord v hk d = (prefixWord t.generator hk d, prefixWord u.generator hk d) :=
    Prod.ext (map_prefixWord (MonoidHom.fst G H) v hk d)
      (map_prefixWord (MonoidHom.snd G H) v hk d)
  apply mulEquiv_of_triangular_pair hp t.generator u.generator t.span_eq_top u.span_eq_top hG hH
  · intro j
    change v j ^ p ∈ generatorPrefix v j.val
    have he : v j ^ p = prefixWord v j.isLt.le (c j).1 := by
      rw [hword]
      exact Prod.ext (ht.1 j) (hu.1 j)
    rw [he]
    exact prefixWord_mem v j.isLt.le _
  · intro j b hb
    change ⁅v j, v b⁆ ∈ generatorPrefix v j.val
    let i : Fin j.val := ⟨b.val, hb⟩
    let hk : i.val ≤ n := i.isLt.le.trans j.isLt.le
    have he : ⁅v j, v b⁆ = prefixWord v hk ((c j).2 i) := by
      rw [hword]
      exact Prod.ext (ht.2 j i) (hu.2 j i)
    rw [he]
    exact generatorPrefix_mono v hb.le (prefixWord_mem v hk _)

/-- Central prime-order factors give an elementary upper bound for group counts at prime powers. -/
theorem g_prime_pow_le {p n : ℕ} [Fact p.Prime] :
    g (p ^ n) ≤ p ^ (n + 1).choose 3 := by
  classical
  have hp : p.Prime := Fact.out
  let R (c : GroupCode p n) (G : FiniteGrp.{0}) :=
    Nat.card G = p ^ n ∧ ∃ t : TriangularTuple p n G, Realizes t c
  let model (c : GroupCode p n) : FiniteGrp.{0} :=
    if h : ∃ G, R c G then h.choose else FiniteGrp.of PUnit
  have hmodel (c : GroupCode p n) (h : ∃ G, R c G) : R c (model c) := by
    simpa only [model, dite_eq_left h] using h.choose_spec
  have hcover : cls '' {G : FiniteGrp.{0} | Nat.card G = p ^ n} ⊆ Set.range (cls ∘ model) := by
    rintro _ ⟨G, hG, rfl⟩
    obtain ⟨t⟩ := exists_triangularTuple hG
    obtain ⟨c, ht⟩ := exists_code hp.pos t
    obtain ⟨hH, u, hu⟩ := hmodel c ⟨G, hG, t, ht⟩
    exact ⟨c, ((cls_eq_iff G _).2 (mulEquiv_of_realizes hp.pos hG hH t u c ht hu)).symm⟩
  calc
    _ ≤ (Set.range (cls ∘ model)).ncard := Set.ncard_le_ncard hcover (Set.finite_range _)
    _ ≤ Nat.card (GroupCode p n) := Nat.card_le_card_of_surjective _ Set.rangeFactorization_surjective
    _ = _ := card_groupCode p n

end Erdos1160.PrimePresentation

/-- info: 'Erdos1160.PrimePresentation.g_prime_pow_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.PrimePresentation.g_prime_pow_le
