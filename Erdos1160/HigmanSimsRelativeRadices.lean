module

public import Erdos1160.FrattiniQuotientStructure
public import Erdos1160.PrimeRelativeNormalForm
public import Mathlib.Combinatorics.Enumerative.Composition

import Erdos1160.RankTwoGroup
import Mathlib.Algebra.Group.TypeTags.Hom

/-!
# Exact relative radices of ordered Sims layer marks
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

open Subgroup PrimePresentation
open scoped BigOperators

variable {G : Type*} [Group G]

/-- Each binary basis mark strictly enlarges the prefix of actual generators.
Its basis coordinate vanishes on all earlier marks. -/
theorem simsGeneratorPrefix_lt_of_binary_marks {d : ℕ}
    (q : G →* Multiplicative (Fin d → ZMod 2))
    (b : Module.Basis (Fin d) (ZMod 2) (Fin d → ZMod 2)) (x : Fin d → G)
    (hx : ∀ i, q (x i) = Multiplicative.ofAdd (b i)) (i : Fin d) :
    generatorPrefix x i.val < generatorPrefix x (i.val + 1) := by
  let χ : G →* Multiplicative (ZMod 2) := (b.coord i).toAddMonoidHom.toMultiplicative.comp q
  have hχ (j : Fin d) : χ (x j) = Multiplicative.ofAdd (if j = i then 1 else 0) := by
    change Multiplicative.ofAdd (b.coord i (Multiplicative.toAdd (q (x j)))) = _
    rw [hx j, toAdd_ofAdd, Module.Basis.coord_apply, Module.Basis.repr_self_apply]
  have hker : generatorPrefix x i.val ≤ χ.ker := by
    rw [generatorPrefix, closure_le]
    rintro _ ⟨j, hj, rfl⟩
    have hj' : j < i := hj
    change χ (x j) = 1
    exact (hχ j).trans (congrArg Multiplicative.ofAdd (ite_eq_right (ne_of_lt hj')))
  refine lt_of_le_of_ne (generatorPrefix_mono x (Nat.le_succ i.val)) ?_
  intro heq
  have hi : x i ∈ generatorPrefix x i.val :=
    heq.symm ▸ mem_generatorPrefix x i (Nat.lt_succ_self i.val)
  have hz : χ (x i) = 1 := hker hi
  rw [hχ, ite_eq_left rfl] at hz
  exact one_ne_zero (Multiplicative.ofAdd.injective hz)

/-- A strictly enlarging generating chain of a group of order `2^m` has
positive relative index exponents whose sum is exactly `m`. -/
theorem exists_simsRelativeIndexExponents [Finite G] {d m : ℕ} (x : Fin d → G)
    (hcard : Nat.card G = 2 ^ m) (hx : closure (Set.range x) = ⊤)
    (hstrict : ∀ i : Fin d, generatorPrefix x i.val < generatorPrefix x (i.val + 1)) :
    ∃ r : Fin d → ℕ, (∀ i, 0 < r i) ∧
      (∀ i : Fin d, (generatorPrefix x i.val).relIndex (generatorPrefix x (i.val + 1)) = 2 ^ r i) ∧
      ∑ i, r i = m := by
  have hentry (i : Fin d) : ∃ t : ℕ, 0 < t ∧
      (generatorPrefix x i.val).relIndex (generatorPrefix x (i.val + 1)) = 2 ^ t := by
    have hdvd : (generatorPrefix x i.val).relIndex (generatorPrefix x (i.val + 1)) ∣ 2 ^ m := by
      rw [← hcard]
      exact (Subgroup.relIndex_dvd_index_of_le (hstrict i).le).trans
        (generatorPrefix x i.val).index_dvd_card
    obtain ⟨t, _, ht⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdvd
    refine ⟨t, Nat.pos_of_ne_zero ?_, ht⟩
    intro hzero
    exact (hstrict i).not_ge (Subgroup.relIndex_eq_one.mp (by simpa only [hzero, pow_zero] using ht))
  choose r hpos hr using hentry
  refine ⟨r, hpos, hr, ?_⟩
  have hprod := card_eq_prod_of_generatorPrefix_relIndex x (fun i => 2 ^ r i) hx hr
  rw [hcard, Finset.prod_pow_eq_pow_sum] at hprod
  exact Nat.pow_right_injective Nat.prime_two.one_lt hprod.symm

/-- The ordered actual relative indices of Frattini basis lifts form a
composition of the logarithm of the layer order. -/
theorem exists_simsRelativeIndexComposition_of_frattini_basis [Finite G] {d m : ℕ}
    (hcard : Nat.card G = 2 ^ m)
    (e : (G ⧸ frattini G) ≃* Multiplicative (Fin d → ZMod 2))
    (b : Module.Basis (Fin d) (ZMod 2) (Fin d → ZMod 2)) (x : Fin d → G)
    (hx : ∀ i, e (QuotientGroup.mk' (frattini G) (x i)) = Multiplicative.ofAdd (b i)) :
    ∃ (c : Composition m) (r : Fin d → ℕ), c.blocks = List.ofFn r ∧
      (∀ i, 0 < r i) ∧ closure (Set.range x) = ⊤ ∧
      (∀ i : Fin d, generatorPrefix x i.val < generatorPrefix x (i.val + 1)) ∧
      ∀ i : Fin d, (generatorPrefix x i.val).relIndex (generatorPrefix x (i.val + 1)) = 2 ^ r i := by
  have hG : IsPGroup 2 G := IsPGroup.of_card hcard
  let e' := (QuotientGroup.quotientMulEquivOfEq (exponentTwoLayer_top_eq_frattini hG)).trans e
  have hx' (i : Fin d) : e' (QuotientGroup.mk' (exponentTwoLayer (⊤ : Subgroup G)) (x i)) =
      Multiplicative.ofAdd (b i) := by
    change e (QuotientGroup.quotientMulEquivOfEq (exponentTwoLayer_top_eq_frattini hG)
      (QuotientGroup.mk (x i))) = _
    rw [QuotientGroup.quotientMulEquivOfEq_mk]
    exact hx i
  have hgen := closure_eq_top_of_lifts_binary_basis hG e' b x hx'
  have hstrict := simsGeneratorPrefix_lt_of_binary_marks
    (e.toMonoidHom.comp (QuotientGroup.mk' (frattini G))) b x hx
  obtain ⟨r, hpos, hr, hsum⟩ := exists_simsRelativeIndexExponents x hcard hgen hstrict
  let c : Composition m :=
    ⟨List.ofFn r, fun {a} ha => (List.forall_mem_ofFn_iff.mpr hpos) a ha,
      (List.sum_ofFn (f := r)).trans hsum⟩
  exact ⟨c, r, rfl, hpos, hgen, hstrict, hr⟩

/-- Exact relative indices of an abelian layer give the actual ordered
normal form at those radices. -/
theorem exists_simsAbelianLayerRelativeNormalForm {A : Type*} [CommGroup A] [Finite A] {d : ℕ}
    (x : Fin d → A) (r : Fin d → ℕ) (hx : closure (Set.range x) = ⊤)
    (hr : ∀ i : Fin d, (generatorPrefix x i.val).relIndex (generatorPrefix x (i.val + 1)) = 2 ^ r i) :
    ∃ e : ((i : Fin d) → Fin (2 ^ r i)) ≃ A,
      ∀ a, e a = relativePrefixWord x (fun i => 2 ^ r i) le_rfl a := by
  refine exists_relativeNormalForm x (fun i => 2 ^ r i) (fun _ => Nat.two_pow_pos _) hx ?_ ?_ hr
  · intro i
    rw [CommGroup.normalizer_eq_top]
    exact mem_top _
  · intro i
    rw [← hr i]
    exact (generatorPrefix x i.val).pow_relIndex_mem (mem_generatorPrefix x i (Nat.lt_succ_self i.val))

end Erdos1160.Higman
