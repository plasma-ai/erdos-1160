module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Abelian groups of order `2^n`

By the structure theorem, an abelian group of order `2^n` is a product of at most `n`
cyclic groups, each of order `2^a` with `a ≤ n`. Reindexing the factors by `Fin r`, every
class is the class of `∏_{i < r} ℤ/2^(a i)` for some `r ≤ n` and `a : Fin r → Fin (n + 1)`.
So there are at most `(n + 1)^(n + 1)` classes.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

/-- The product `∏_{i < r} ℤ/2^(a i)`, written multiplicatively. -/
noncomputable def cyclicProduct (n : ℕ) (x : Σ r : Fin (n + 1), Fin r → Fin (n + 1)) :
    FiniteGrp.{0} :=
  FiniteGrp.of ((i : Fin x.1) → Multiplicative (ZMod (2 ^ (x.2 i : ℕ))))

/-- Every abelian group of order `2^n` is isomorphic to one of the products `cyclicProduct`. -/
theorem exists_cyclicProduct (n : ℕ) (G : FiniteGrp.{0}) (hG : Nat.card G = 2 ^ n)
    (hab : IsAbelian G) : ∃ x, Nonempty (G ≃* cyclicProduct n x) := by
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hab }
  obtain ⟨ι, _, f, hf, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  have hprod : ∏ i, f i = 2 ^ n := by
    rw [← hG, Nat.card_congr e.toEquiv, Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : NeZero (f i) := ⟨by have := hf i; omega⟩
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  -- Each factor is a power of two with exponent at most `n`.
  have hpow : ∀ i, ∃ a ≤ n, f i = 2 ^ a := fun i =>
    (Nat.dvd_prime_pow Nat.prime_two).1 (hprod ▸ Finset.dvd_prod_of_mem f (Finset.mem_univ i))
  choose a ha hfa using hpow
  -- There are at most `n` factors.
  have hcard : Fintype.card ι ≤ n := by
    have h2 : 2 ^ Fintype.card ι ≤ 2 ^ n := by
      rw [← hprod, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod fun i _ => hf i
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2
  let σ := Fintype.equivFin ι
  -- Reindex the factors by `Fin r` and replace each order `f i` by `2 ^ a i`.
  let reindex : ((i : ι) → Multiplicative (ZMod (f i))) ≃*
      ((j : Fin (Fintype.card ι)) → Multiplicative (ZMod (f (σ.symm j)))) :=
    { Equiv.piCongrLeft' (fun i => Multiplicative (ZMod (f i))) σ with
      map_mul' := fun _ _ => rfl }
  let recast : ((j : Fin (Fintype.card ι)) → Multiplicative (ZMod (f (σ.symm j)))) ≃*
      ((j : Fin (Fintype.card ι)) → Multiplicative (ZMod (2 ^ a (σ.symm j)))) :=
    MulEquiv.piCongrRight fun j =>
      AddEquiv.toMultiplicative (ZMod.ringEquivCongr (hfa (σ.symm j))).toAddEquiv
  exact ⟨⟨⟨Fintype.card ι, by omega⟩, fun j => ⟨a (σ.symm j), by have := ha (σ.symm j); omega⟩⟩,
    ⟨e.trans (reindex.trans recast)⟩⟩

/-- The abelian and nonabelian classes of each order partition all classes. -/
theorem g_eq_abelian_add_nonabelian (n : ℕ) :
    g n = gWith IsAbelian n + gWith (fun G => ¬ IsAbelian G) n :=
  g_eq_gWith_add_gWith _ (fun G H ⟨e⟩ hG a b => by
    apply e.symm.injective
    rw [map_mul, map_mul, hG]) n

/-- There are at most `(n + 1)^(n + 1)` abelian groups of order `2^n`. -/
theorem gWith_abelian_le (n : ℕ) : gWith IsAbelian (2 ^ n) ≤ (n + 1) ^ (n + 1) := by
  classical
  let F := fun x : (Σ r : Fin (n + 1), Fin r → Fin (n + 1)) => cls (cyclicProduct n x)
  have hsub : cls '' {G : FiniteGrp.{0} | Nat.card G = 2 ^ n ∧ IsAbelian G} ⊆
      ((Finset.univ.image F : Finset _) : Set _) := by
    rintro _ ⟨G, ⟨hG, hab⟩, rfl⟩
    obtain ⟨x, ⟨e⟩⟩ := exists_cyclicProduct n G hG hab
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact ⟨x, ((cls_eq_iff _ _).2 ⟨e⟩).symm⟩
  calc gWith IsAbelian (2 ^ n)
      ≤ ((Finset.univ.image F : Finset _) : Set _).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (Finset.univ.image F).card := Set.ncard_coe_finset _
    _ ≤ (Finset.univ : Finset (Σ r : Fin (n + 1), Fin r → Fin (n + 1))).card :=
        Finset.card_image_le
    _ = ∑ r : Fin (n + 1), (n + 1) ^ (r : ℕ) := by
        rw [Finset.card_univ, Fintype.card_sigma]
        simp
    _ ≤ ∑ _r : Fin (n + 1), (n + 1) ^ n :=
        Finset.sum_le_sum fun r _ => Nat.pow_le_pow_right (by omega) (by omega)
    _ = (n + 1) ^ (n + 1) := by simp [pow_succ, mul_comm]

end Erdos1160
