module

public import Erdos1160.Classes
public import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Abelian groups of order 27

The cyclic factors of an abelian group of order 27 have orders that are powers of three.
Their exponents partition three, so the group is cyclic, a product of cyclic groups of orders
nine and three, or elementary abelian.
-/

@[expose] public section

open CategoryTheory

namespace Erdos1160

private abbrev Cyclic27 := Multiplicative (ZMod 27)

private abbrev Cyclic9Times3 := Multiplicative (ZMod 9) × Multiplicative (ZMod 3)

private abbrev ElementaryAbelian27 := Fin 3 → Multiplicative (ZMod 3)

private def castZMod {n m : ℕ} (h : n = m) :
    Multiplicative (ZMod n) ≃* Multiplicative (ZMod m) :=
  AddEquiv.toMultiplicative (ZMod.ringEquivCongr h).toAddEquiv

private theorem product_order_twenty_seven (r : ℕ) (b : Fin r → ℕ)
    (hb : ∀ i, 1 ≤ b i) (hs : ∑ i, b i = 3) (hr : r ≤ 3) :
    let P := (i : Fin r) → Multiplicative (ZMod (3 ^ b i))
    Nonempty (P ≃* Cyclic27) ∨ Nonempty (P ≃* Cyclic9Times3) ∨
      Nonempty (P ≃* ElementaryAbelian27) := by
  dsimp only
  interval_cases r
  · simp at hs
  · left
    have h0 : b (0 : Fin 1) = 3 := by simpa using hs
    have hd : b (default : Fin 1) = 3 := by
      rw [show (default : Fin 1) = 0 from Subsingleton.elim _ _, h0]
    exact ⟨(MulEquiv.piUnique _).trans (castZMod (by rw [hd]; rfl))⟩
  · right
    left
    have hsum : b 0 + b 1 = 3 := by simpa only [Fin.sum_univ_two] using hs
    have h0 := hb 0
    have h1 := hb 1
    have hcases : (b 0 = 2 ∧ b 1 = 1) ∨ (b 0 = 1 ∧ b 1 = 2) := by omega
    let M (i : Fin 2) := Multiplicative (ZMod (3 ^ b i))
    let e : ((i : Fin 2) → M i) ≃* M 0 × M 1 :=
      { piFinTwoEquiv M with map_mul' := fun _ _ => rfl }
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact ⟨e.trans (MulEquiv.prodCongr
        (castZMod (by rw [h0]; rfl)) (castZMod (by rw [h1]; rfl)))⟩
    · let swap : M 0 × M 1 ≃* M 1 × M 0 := MulEquiv.prodComm
      exact ⟨e.trans (swap.trans (MulEquiv.prodCongr
        (castZMod (by rw [h1]; rfl)) (castZMod (by rw [h0]; rfl))))⟩
  · right
    right
    have hsum : b 0 + b 1 + b 2 = 3 := by simpa only [Fin.sum_univ_three] using hs
    have h0 := hb 0
    have h1 := hb 1
    have h2 := hb 2
    have hb1 (i : Fin 3) : b i = 1 := by
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by
        fin_cases i <;> decide
      rcases hi with rfl | rfl | rfl <;> omega
    exact ⟨MulEquiv.piCongrRight fun i => castZMod (by rw [hb1 i, pow_one])⟩

/-- An abelian group of order twenty-seven is cyclic, mixed cyclic, or elementary abelian. -/
theorem abelian_order_twenty_seven_models (G : FiniteGrp.{0})
    (hG : Nat.card G = 27) (hab : IsAbelian G) :
    Nonempty (G ≃* Multiplicative (ZMod 27)) ∨
      Nonempty (G ≃* (Multiplicative (ZMod 9) × Multiplicative (ZMod 3))) ∨
      Nonempty (G ≃* (Fin 3 → Multiplicative (ZMod 3))) := by
  classical
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hab }
  obtain ⟨ι, _, f, hf, ⟨e⟩⟩ := CommGroup.equiv_prod_multiplicative_zmod_of_finite G
  have hprod : ∏ i, f i = 3 ^ 3 := by
    rw [show 3 ^ 3 = 27 from rfl, ← hG, Nat.card_congr e.toEquiv, Nat.card_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    have : NeZero (f i) := ⟨by have := hf i; omega⟩
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hpow : ∀ i, ∃ a ≤ 3, f i = 3 ^ a := fun i =>
    (Nat.dvd_prime_pow Nat.prime_three).1 (hprod ▸ Finset.dvd_prod_of_mem f (Finset.mem_univ i))
  choose a _ hfa using hpow
  have ha (i : ι) : 1 ≤ a i := by
    by_contra! hi
    have hz : a i = 0 := by omega
    have h := hf i
    rw [hfa i, hz, pow_zero] at h
    omega
  have hs : ∑ i, a i = 3 := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 3)
    change 3 ^ (∑ i, a i) = 3 ^ 3
    rw [← Finset.prod_pow_eq_pow_sum]
    simpa only [← hfa] using hprod
  have hr : Fintype.card ι ≤ 3 := by
    rw [← hs, ← Finset.card_univ]
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
      (Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) => ha i)
  let σ := Fintype.equivFin ι
  let b (j : Fin (Fintype.card ι)) := a (σ.symm j)
  have hbs : ∑ j, b j = 3 :=
    (Fintype.sum_equiv σ a b (by intro i; simp [b])).symm.trans hs
  let reindex : ((i : ι) → Multiplicative (ZMod (f i))) ≃*
      ((j : Fin (Fintype.card ι)) → Multiplicative (ZMod (f (σ.symm j)))) :=
    { Equiv.piCongrLeft' (fun i => Multiplicative (ZMod (f i))) σ with
      map_mul' := fun _ _ => rfl }
  let recast : ((j : Fin (Fintype.card ι)) → Multiplicative (ZMod (f (σ.symm j)))) ≃*
      ((j : Fin (Fintype.card ι)) → Multiplicative (ZMod (3 ^ b j))) :=
    MulEquiv.piCongrRight fun j => castZMod (hfa (σ.symm j))
  let e' := e.trans (reindex.trans recast)
  rcases product_order_twenty_seven _ b (fun i => ha (σ.symm i)) hbs hr with
    hC | hD | hE
  · obtain ⟨eC⟩ := hC
    exact Or.inl ⟨e'.trans eC⟩
  · obtain ⟨eD⟩ := hD
    exact Or.inr (Or.inl ⟨e'.trans eD⟩)
  · obtain ⟨eE⟩ := hE
    exact Or.inr (Or.inr ⟨e'.trans eE⟩)

/-- The cyclic, mixed cyclic, and elementary abelian groups give exactly three classes. -/
theorem gWith_abelian_order_twenty_seven : gWith IsAbelian 27 = 3 := by
  classical
  let C := FiniteGrp.of Cyclic27
  let D := FiniteGrp.of Cyclic9Times3
  let E := FiniteGrp.of ElementaryAbelian27
  have hC : Nat.card C = 27 := by
    change Nat.card Cyclic27 = 27
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hD : Nat.card D = 27 := by
    change Nat.card Cyclic9Times3 = 27
    rw [Nat.card_prod, Nat.card_congr Multiplicative.toAdd,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_zmod]
  have hE : Nat.card E = 27 := by
    change Nat.card ElementaryAbelian27 = 27
    rw [Nat.card_pi]
    simp
  have expC : Monoid.exponent C = 27 := ZMod.exponent 27
  have expD : Monoid.exponent D = 9 := by
    change Monoid.exponent Cyclic9Times3 = 9
    rw [Monoid.exponent_prod, Monoid.exponent_multiplicative,
      Monoid.exponent_multiplicative, ZMod.exponent, ZMod.exponent, lcm_eq_nat_lcm]
    decide
  have expE : Monoid.exponent E = 3 := by
    change Monoid.exponent ElementaryAbelian27 = 3
    rw [Monoid.exponent_pi]
    simp only [Monoid.exponent_multiplicative, ZMod.exponent]
    exact Nat.dvd_antisymm (Finset.lcm_dvd fun _ _ => dvd_rfl)
      (Finset.dvd_lcm (Finset.mem_univ (0 : Fin 3)))
  have hclasses : classesWith IsAbelian 27 = {cls C, cls D, cls E} := by
    ext x
    constructor
    · rintro ⟨G, ⟨hG, hab⟩, rfl⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, cls_eq_iff]
      exact abelian_order_twenty_seven_models G hG hab
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl | rfl)
      · exact ⟨C, ⟨hC, fun a b => @mul_comm Cyclic27 _ a b⟩, rfl⟩
      · exact ⟨D, ⟨hD, fun a b => @mul_comm Cyclic9Times3 _ a b⟩, rfl⟩
      · exact ⟨E, ⟨hE, fun a b => @mul_comm ElementaryAbelian27 _ a b⟩, rfl⟩
  have cls_ne_of_exponent_ne (A B : FiniteGrp.{0})
      (h : Monoid.exponent A ≠ Monoid.exponent B) : cls A ≠ cls B := by
    intro hAB
    obtain ⟨e⟩ := (cls_eq_iff A B).mp hAB
    exact h (Monoid.exponent_eq_of_mulEquiv e)
  have hCD := cls_ne_of_exponent_ne C D (by simp [expC, expD])
  have hCE := cls_ne_of_exponent_ne C E (by simp [expC, expE])
  have hDE := cls_ne_of_exponent_ne D E (by simp [expD, expE])
  change (classesWith IsAbelian 27).ncard = 3
  rw [hclasses, Set.ncard_insert_of_notMem (by simp [hCD, hCE]), Set.ncard_pair hDE]

/-- There are at most three abelian isomorphism classes of order 27. -/
theorem gWith_abelian_order_twenty_seven_le : gWith IsAbelian 27 ≤ 3 :=
  gWith_abelian_order_twenty_seven.le

/--
info: 'Erdos1160.gWith_abelian_order_twenty_seven' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gWith_abelian_order_twenty_seven

/--
info: 'Erdos1160.gWith_abelian_order_twenty_seven_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gWith_abelian_order_twenty_seven_le

end Erdos1160
