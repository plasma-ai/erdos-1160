module

public import Mathlib.Algebra.Group.Subgroup.Lattice

meta import Lean.Elab.Tactic.Omega

/-!
# Propagating a homogeneous Sims defect by ordinary layer generation
-/

@[expose] public section

set_option autoImplicit false

namespace Erdos1160.Higman

/-- A biadditive homogeneous operation with the indicated excess. -/
abbrev SimsHomogeneousOperation (L : ℕ → Type*) [∀ i, AddCommGroup (L i)] (ξ : ℕ) :=
  ∀ i j : ℕ, L i →+ L j →+ L (i + j + ξ)

variable {L : ℕ → Type*} [∀ i, AddCommGroup (L i)]

/-- Move a layer value along an equality of weight indices. -/
def simsHomogeneousCast (L : ℕ → Type*) [∀ i, AddCommGroup (L i)] {a b : ℕ} (h : a = b) :
    L a →+ L b := by
  subst b
  exact AddMonoidHom.id _

theorem simsHomogeneousCast_injective {a b : ℕ} (h : a = b) :
    Function.Injective (simsHomogeneousCast L h) := by
  subst b
  exact fun _ _ he => he

/-- Skew-symmetry after moving the two values to the same weight. -/
def SimsHomogeneousSkew {ξ : ℕ} (D : SimsHomogeneousOperation L ξ) : Prop :=
  ∀ (i j : ℕ) (x : L i) (y : L j),
    D i j x y = -simsHomogeneousCast L (by omega : j + i + ξ = i + j + ξ) (D j i y x)

/-- The six terms of the actual homogeneous Hall-Witt comparison. The
right-only tails give the ordinary brackets of shifted defects with
the third input. -/
def SimsHomogeneousSixTerms {ξ : ℕ} (B : SimsHomogeneousOperation L 0)
    (D : SimsHomogeneousOperation L ξ) : Prop :=
  ∀ (i j k : ℕ), 0 < i → 0 < j → 0 < k → ∀ (x : L i) (y : L j) (z : L k),
    (D (i + j) k (B i j x y) z +
      simsHomogeneousCast L (by omega : i + j + ξ + k + 0 = i + j + k + ξ)
        (B (i + j + ξ) k (D i j x y) z)) +
      (simsHomogeneousCast L (by omega : j + k + i + ξ = i + j + k + ξ)
        (D (j + k) i (B j k y z) x) +
      simsHomogeneousCast L (by omega : j + k + ξ + i + 0 = i + j + k + ξ)
        (B (j + k + ξ) i (D j k y z) x)) +
      (simsHomogeneousCast L (by omega : k + i + j + ξ = i + j + k + ξ)
        (D (k + i) j (B k i z x) y) +
      simsHomogeneousCast L (by omega : k + i + ξ + j + 0 = i + j + k + ξ)
        (B (k + i + ξ) j (D k i z x) y)) = 0

private theorem simsHomogeneousSkew_zero_swap {ξ : ℕ} {D : SimsHomogeneousOperation L ξ}
    (hD : SimsHomogeneousSkew D) {i j : ℕ} {x : L i} {y : L j} (h : D i j x y = 0) :
    D j i y x = 0 := by
  rw [hD j i y x, h, map_zero, neg_zero]

/-- The elements of a layer whose entire homogeneous defect row vanishes. -/
def simsHomogeneousRowAnnihilator {ξ : ℕ} (D : SimsHomogeneousOperation L ξ) (i : ℕ) :
    AddSubgroup (L i) where
  carrier := {x | ∀ (j : ℕ), 0 < j → ∀ y : L j, D i j x y = 0}
  zero_mem' := by
    intro j _ y
    rw [map_zero, AddMonoidHom.zero_apply]
  add_mem' := by
    intro x z hx hz j hj y
    change D i j (x + z) y = 0
    rw [map_add, AddMonoidHom.add_apply, hx j hj y, hz j hj y, add_zero]
  neg_mem' := by
    intro x hx j hj y
    change D i j (-x) y = 0
    rw [map_neg, AddMonoidHom.neg_apply, hx j hj y, neg_zero]

/-- The six-term law closes the row annihilators under the homogeneous
bracket itself. -/
theorem simsHomogeneousRowAnnihilator_bracket {ξ : ℕ}
    {B : SimsHomogeneousOperation L 0} {D : SimsHomogeneousOperation L ξ}
    (hD : SimsHomogeneousSkew D) (hSix : SimsHomogeneousSixTerms B D)
    {i j : ℕ} (hi : 0 < i) (hj : 0 < j) {x : L i} {y : L j}
    (hx : x ∈ simsHomogeneousRowAnnihilator D i) (hy : y ∈ simsHomogeneousRowAnnihilator D j) :
    B i j x y ∈ simsHomogeneousRowAnnihilator D (i + j) := by
  change ∀ (k : ℕ), 0 < k → ∀ z : L k, D i k x z = 0 at hx
  change ∀ (k : ℕ), 0 < k → ∀ z : L k, D j k y z = 0 at hy
  change ∀ (k : ℕ), 0 < k → ∀ z : L k, D (i + j) k (B i j x y) z = 0
  intro k hk z
  have hyzx : D (j + k) i (B j k y z) x = 0 :=
    simsHomogeneousSkew_zero_swap hD (hx (j + k) (Nat.add_pos_left hj k) (B j k y z))
  have hzxy : D (k + i) j (B k i z x) y = 0 :=
    simsHomogeneousSkew_zero_swap hD (hy (k + i) (Nat.add_pos_left hk i) (B k i z x))
  have hzx : D k i z x = 0 := simsHomogeneousSkew_zero_swap hD (hx k hk z)
  simpa only [hyzx, hzxy, hx j hj y, hy k hk z, hzx, map_zero, AddMonoidHom.zero_apply, add_zero] using
    hSix i j k hi hj hk x y z

/-- Ordinary generation propagates membership in bracket-closed layer
subgroups from the core to every higher layer. -/
theorem simsHomogeneousLayerSubgroups_highRows {B : SimsHomogeneousOperation L 0}
    (R : ∀ i, AddSubgroup (L i))
    (hclosed : ∀ {i j : ℕ}, 0 < i → 0 < j → ∀ {x : L i} {y : L j}, x ∈ R i → y ∈ R j → B i j x y ∈ R (i + j))
    (core : Set (L 1)) (hcore : ∀ x ∈ core, x ∈ R 1)
    (h₂ : AddSubgroup.closure {z : L 2 | ∃ x ∈ core, ∃ y ∈ core, B 1 1 x y = z} = ⊤)
    (hstep : ∀ i, 2 ≤ i →
      AddSubgroup.closure {z : L (i + 1) | ∃ (x : L i), ∃ y ∈ core, B i 1 x y = z} = ⊤) :
    ∀ i, 2 ≤ i → ∀ x : L i, x ∈ R i := by
  have hall (n : ℕ) : ∀ x : L (n + 2), x ∈ R (n + 2) := by
    induction n with
    | zero =>
      have hle : AddSubgroup.closure {z : L 2 | ∃ x ∈ core, ∃ y ∈ core, B 1 1 x y = z} ≤
          R 2 := by
        apply (AddSubgroup.closure_le _).mpr
        rintro _ ⟨x, hx, y, hy, rfl⟩
        exact hclosed Nat.zero_lt_one Nat.zero_lt_one
          (hcore x hx) (hcore y hy)
      rw [h₂] at hle
      exact fun x => hle (AddSubgroup.mem_top x)
    | succ n ih =>
      have hle : AddSubgroup.closure {z : L (n + 2 + 1) |
          ∃ (x : L (n + 2)), ∃ y ∈ core, B (n + 2) 1 x y = z} ≤
            R (n + 2 + 1) := by
        apply (AddSubgroup.closure_le _).mpr
        rintro _ ⟨x, y, hy, rfl⟩
        exact hclosed (Nat.succ_pos _) Nat.zero_lt_one
          (ih x) (hcore y hy)
      rw [hstep (n + 2) (by omega)] at hle
      exact fun x => hle (AddSubgroup.mem_top x)
  intro i hi x
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hi
  have he : i = n + 2 := hn.trans (Nat.add_comm 2 n)
  clear hn
  subst i
  exact hall n x

/-- Once the rows on the core are zero, generation of the second layer
and of each successor forces all the higher homogeneous rows to vanish. -/
theorem simsHomogeneousDefect_highRows {ξ : ℕ}
    {B : SimsHomogeneousOperation L 0} {D : SimsHomogeneousOperation L ξ}
    (hD : SimsHomogeneousSkew D) (hSix : SimsHomogeneousSixTerms B D)
    (core : Set (L 1)) (hcore : ∀ x ∈ core, x ∈ simsHomogeneousRowAnnihilator D 1)
    (h₂ : AddSubgroup.closure {z : L 2 | ∃ x ∈ core, ∃ y ∈ core, B 1 1 x y = z} = ⊤)
    (hstep : ∀ i, 2 ≤ i →
      AddSubgroup.closure {z : L (i + 1) | ∃ (x : L i), ∃ y ∈ core, B i 1 x y = z} = ⊤) :
    ∀ i, 2 ≤ i → ∀ x : L i, x ∈ simsHomogeneousRowAnnihilator D i := by
  exact simsHomogeneousLayerSubgroups_highRows (B := B) (simsHomogeneousRowAnnihilator D)
    (fun {i j} hi hj {x y} hx hy => simsHomogeneousRowAnnihilator_bracket hD hSix (i := i) (j := j) hi hj (x := x) (y := y) hx hy)
    core hcore h₂ hstep

/-- For first-layer pairs, the final surviving Hall-Witt term says that a
core element acts trivially on their homogeneous defect. -/
theorem simsHomogeneousDefect_firstAdjoint_zero {ξ : ℕ}
    {B : SimsHomogeneousOperation L 0} {D : SimsHomogeneousOperation L ξ}
    (hB : SimsHomogeneousSkew B) (hD : SimsHomogeneousSkew D) (hSix : SimsHomogeneousSixTerms B D)
    (h₂ : ∀ v : L 2, v ∈ simsHomogeneousRowAnnihilator D 2)
    (x y h : L 1) (hh : h ∈ simsHomogeneousRowAnnihilator D 1) :
    B 1 (2 + ξ) h (D 1 1 x y) = 0 := by
  have hxy : D 2 1 (B 1 1 x y) h = 0 := h₂ (B 1 1 x y) 1 Nat.zero_lt_one h
  have hyh : D 2 1 (B 1 1 y h) x = 0 := h₂ (B 1 1 y h) 1 Nat.zero_lt_one x
  have hhx : D 2 1 (B 1 1 h x) y = 0 := h₂ (B 1 1 h x) 1 Nat.zero_lt_one y
  have hDhx : D 1 1 h x = 0 := hh 1 Nat.zero_lt_one x
  have hDyh : D 1 1 y h = 0 := simsHomogeneousSkew_zero_swap hD (hh 1 Nat.zero_lt_one y)
  let f := simsHomogeneousCast L (by omega : 2 + ξ + 1 + 0 = 3 + ξ)
  have he : f (B (2 + ξ) 1 (D 1 1 x y) h) = 0 := by
    simpa only [hxy, hyh, hhx, hDhx, hDyh, map_zero, AddMonoidHom.zero_apply, zero_add, add_zero]
      using hSix 1 1 1 Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one x y h
  have hr : B (2 + ξ) 1 (D 1 1 x y) h = 0 :=
    simsHomogeneousCast_injective _ (he.trans (map_zero f).symm)
  exact simsHomogeneousSkew_zero_swap hB hr

end Erdos1160.Higman

/--
info: 'Erdos1160.Higman.simsHomogeneousDefect_highRows' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.simsHomogeneousDefect_highRows

/--
info: 'Erdos1160.Higman.simsHomogeneousDefect_firstAdjoint_zero' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.simsHomogeneousDefect_firstAdjoint_zero
