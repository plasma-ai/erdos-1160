module

public import Erdos1160.PrimeRelativeMarkedEquiv

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.OfFn
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Relative normal forms with the specified orders
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.PrimePresentation

open Subgroup
open scoped BigOperators

variable {G H : Type*} [Group G] [Group H]

/-- The ordered powered word on a prefix, with the relative order of
each position as its own exponent bound. -/
def relativePrefixWord {n k : ℕ} (x : Fin n → G) (r : Fin n → ℕ) (hk : k ≤ n)
    (d : (i : Fin k) → Fin (r (Fin.castLE hk i))) : G :=
  (List.ofFn fun i : Fin k => x (Fin.castLE hk i) ^ (d i).val).prod

theorem relativePrefixWord_succ {n k : ℕ} (x : Fin n → G) (r : Fin n → ℕ)
    (hk : k + 1 ≤ n) (d : (i : Fin (k + 1)) → Fin (r (Fin.castLE hk i))) :
    relativePrefixWord x r hk d =
      relativePrefixWord x r (Nat.le_of_succ_le hk) (fun i => d i.castSucc) *
        x ⟨k, hk⟩ ^ (d (Fin.last k)).val := by
  rw [relativePrefixWord, List.ofFn_succ', List.prod_concat]
  rfl

theorem map_relativePrefixWord {n k : ℕ} (f : G →* H) (x : Fin n → G)
    (r : Fin n → ℕ) (hk : k ≤ n) (d : (i : Fin k) → Fin (r (Fin.castLE hk i))) :
    f (relativePrefixWord x r hk d) = relativePrefixWord (f ∘ x) r hk d := by
  rw [relativePrefixWord, relativePrefixWord, map_list_prod, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  exact map_pow f _ _

/-- The prefix collection proof works with a separate positive exponent
bound at each position. -/
theorem exists_relativePrefixWord [Finite G] {n k : ℕ}
    (x : Fin n → G) (r : Fin n → ℕ) (hr : ∀ j, 0 < r j)
    (hn : ∀ j, x j ∈ normalizer (generatorPrefix x j.val : Set G))
    (hp : ∀ j, x j ^ r j ∈ generatorPrefix x j.val)
    (hk : k ≤ n) {g : G} (hg : g ∈ generatorPrefix x k) :
    ∃ d : (i : Fin k) → Fin (r (Fin.castLE hk i)), g = relativePrefixWord x r hk d := by
  induction k generalizing g with
  | zero =>
    have hg₁ : g = 1 := by simpa [generatorPrefix] using hg
    exact ⟨(fun i => Fin.elim0 i), by simp [relativePrefixWord, hg₁]⟩
  | succ k ih =>
    let j : Fin n := ⟨k, hk⟩
    have hm : g ∈ closure (insert (x j) (generatorPrefix x k : Set G)) := by
      rw [← generatorPrefix_succ x j]
      exact hg
    obtain ⟨u, i, hu⟩ := exists_mul_pow_of_mem_closure_insert (hr j)
      (generatorPrefix x k) (x j) (hn j) (hp j) hm
    obtain ⟨d, hd⟩ := ih (Nat.le_of_succ_le hk) u.property
    refine ⟨Fin.snoc (α := fun i : Fin (k + 1) => Fin (r (Fin.castLE hk i))) d i, ?_⟩
    rw [relativePrefixWord_succ]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact hu.trans (congrArg (fun v => v * x j ^ i.val) hd)

/-- Exact consecutive relative indices make the ordered bounded words
a bijective normal form. -/
theorem exists_relativeNormalForm [Finite G] {n : ℕ}
    (x : Fin n → G) (r : Fin n → ℕ) (hr : ∀ j, 0 < r j)
    (hx : closure (Set.range x) = ⊤)
    (hn : ∀ j, x j ∈ normalizer (generatorPrefix x j.val : Set G))
    (hp : ∀ j, x j ^ r j ∈ generatorPrefix x j.val)
    (hi : ∀ j, (generatorPrefix x j.val).relIndex (generatorPrefix x (j.val + 1)) = r j) :
    ∃ e : ((i : Fin n) → Fin (r i)) ≃ G,
      ∀ d, e d = relativePrefixWord x r le_rfl d := by
  classical
  let f (d : (i : Fin n) → Fin (r i)) := relativePrefixWord x r le_rfl d
  have hgen : generatorPrefix x n = ⊤ := by
    rw [generatorPrefix, show {j : Fin n | j.val < n} = Set.univ from
      Set.eq_univ_of_forall Fin.isLt, Set.image_univ, hx]
  have hf : Function.Surjective f := by
    intro g
    have hg : g ∈ generatorPrefix x n := hgen.symm ▸ mem_top g
    obtain ⟨d, hd⟩ := exists_relativePrefixWord x r hr hn hp le_rfl hg
    exact ⟨d, hd.symm⟩
  have hc : Nat.card ((i : Fin n) → Fin (r i)) ≤ Nat.card G := by
    rw [Nat.card_pi, card_eq_prod_of_generatorPrefix_relIndex x r hx hi]
    simp only [Nat.card_fin, le_refl]
  exact ⟨Equiv.ofBijective f (hf.bijective_of_nat_card_le hc), fun _ => rfl⟩

end Erdos1160.PrimePresentation
