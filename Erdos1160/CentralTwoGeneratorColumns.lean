module

public import Erdos1160.CentralTwoCocycleTransport

/-!
# Generator columns of binary central factor sets

A table of generator words fixes the lifts along its edges. The factor set
values on right multiplication by generators determine the other values.
-/

@[expose] public section

namespace Erdos1160

variable {Q I : Type*} [Group Q]

/-- Generator words with a consistent predecessor for every nonidentity element. -/
structure CentralTwoGeneratorWords (Q I : Type*) [Group Q] where
  generator : I → Q
  word : Q → List I
  word_one : word 1 = []
  word_generator : ∀ i, word (generator i) = [i]
  prod_word : ∀ q, ((word q).map generator).prod = q
  word_step : ∀ q, q ≠ 1 → ∃ p i, q = p * generator i ∧ word q = word p ++ [i]

namespace CentralTwoGeneratorWords

variable (w : CentralTwoGeneratorWords Q I)

/-- Accumulate generator entries along a word from a specified prefix. -/
def columnWalk {A : Type*} [AddCommMonoid A]
    (generator : I → Q) (put : Q → I → A) (a : Q) : Q → List I → A
  | _, [] => 0
  | b, i :: tail => put (a * b) i + columnWalk generator put a (b * generator i) tail

private theorem columnWalk_append {A : Type*} [AddCommMonoid A]
    (generator : I → Q) (put : Q → I → A) (a b : Q) (xs ys : List I) :
    columnWalk generator put a b (xs ++ ys) = columnWalk generator put a b xs +
      columnWalk generator put a (b * (xs.map generator).prod) ys := by
  induction xs generalizing b with
  | nil => simp [columnWalk]
  | cons i xs ih => simp [columnWalk, ih, mul_assoc, add_assoc]

/-- Recover a factor set value from generator columns by walking the second word. -/
def columnEval {A : Type*} [AddCommMonoid A] (put : Q → I → A) (a b : Q) : A :=
  columnWalk w.generator put a 1 (w.word b)

@[simp] theorem columnEval_one {A : Type*} [AddCommMonoid A] (put : Q → I → A) (a : Q) :
    w.columnEval put a 1 = 0 := by
  simp [columnEval, w.word_one, columnWalk]

@[simp] theorem columnEval_generator {A : Type*} [AddCommMonoid A]
    (put : Q → I → A) (a : Q) (i : I) : w.columnEval put a (w.generator i) = put a i := by
  simp [columnEval, w.word_generator, columnWalk]

/-- A tree edge adds exactly one generator entry to the column evaluation. -/
theorem columnEval_step {A : Type*} [AddCommMonoid A] (put : Q → I → A) (a b : Q) (i : I)
    (h : w.word (b * w.generator i) = w.word b ++ [i]) :
    w.columnEval put a (b * w.generator i) = w.columnEval put a b + put (a * b) i := by
  unfold columnEval
  rw [h, columnWalk_append, w.prod_word]
  simp [columnWalk]

/-- Evaluation along generator words is linear in the generator entries. -/
theorem columnEval_add {A : Type*} [AddCommMonoid A] (x y : Q → I → A) (a b : Q) :
    w.columnEval (x + y) a b = w.columnEval x a b + w.columnEval y a b := by
  unfold columnEval
  generalize w.word b = path
  generalize (1 : Q) = start
  induction path generalizing start with
  | nil => simp [columnWalk]
  | cons i path ih => simp only [columnWalk, Pi.add_apply, ih, add_add_add_comm]

/-- An additive map commutes with evaluation along generator words. -/
theorem map_columnEval {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (φ : A →+ B) (put : Q → I → A) (a b : Q) :
    φ (w.columnEval put a b) = w.columnEval (fun q i => φ (put q i)) a b := by
  unfold columnEval
  generalize w.word b = path
  generalize (1 : Q) = start
  induction path generalizing start with
  | nil => simp [columnWalk]
  | cons i path ih => simp [columnWalk, ih]

/-- The entries on right multiplication by the chosen generators. -/
def columns (c : Q → Q → ZMod 2) (a : Q) (i : I) : ZMod 2 := c a (w.generator i)

/-- A factor set vanishes on the generator edges of the word tree. -/
def ColumnsNormalized (c : Q → Q → ZMod 2) : Prop :=
  ∀ a i, w.word (a * w.generator i) = w.word a ++ [i] → c a (w.generator i) = 0

/-- Choose word lifts in any central extension to realize the tree normalization. -/
theorem exists_normalized_coordinates {H : Type*} [gH : Group H]
    (S : GroupExtension CentralTwo H Q) (hc : S.inl.range ≤ Subgroup.center H) :
    ∃ (c : Q → Q → ZMod 2) (h : IsCentralTwoCocycle c), w.ColumnsNormalized c ∧
      ∃ e : @MulEquiv (Q × ZMod 2) H (centralTwoGroup c h).toMul gH.toMul,
        ∀ x, S.rightHom (e x) = x.1 := by
  obtain ⟨c, h, hz, e, he⟩ := centralTwo_coordinates_of_words S hc
    (fun q => (w.word q).map w.generator) w.prod_word (by rw [w.word_one, List.map_nil])
  refine ⟨c, h, ?_, e, he⟩
  intro a i hstep
  exact hz a (w.generator i) (by simp [hstep, w.word_generator])

/-- The generator entries recover every value of a tree-normalized cocycle. -/
theorem cocycle_eq_columnEval {c : Q → Q → ZMod 2} (hc : IsCentralTwoCocycle c)
    (hz : w.ColumnsNormalized c) (a b : Q) : c a b = w.columnEval (w.columns c) a b := by
  let size := fun q => (w.word q).length
  induction b using WellFounded.induction (measure size).wf with
  | h b ih =>
    by_cases hb : b = 1
    · subst b
      rw [hc.2.2, columnEval_one]
    · obtain ⟨p, i, hprod, hword⟩ := w.word_step b hb
      have hsize : size p < size b := by simp [size, hword]
      have hedge : w.word (p * w.generator i) = w.word p ++ [i] := hprod ▸ hword
      have hassoc := hc.1 a p (w.generator i)
      rw [hz p i hedge, zero_add] at hassoc
      rw [hprod, ← hassoc, w.columnEval_step _ _ _ _ hedge, ← ih p hsize]
      rfl

/-- A raw associativity row using only generator columns. -/
def assocRow {A : Type*} [AddCommMonoid A] (put : Q → I → A) (a b : Q) (i : I) : A :=
  w.columnEval put a b + put (a * b) i + put b i + w.columnEval put a (b * w.generator i)

/-- Mapping a row evaluates the mapped generator entries. -/
theorem map_assocRow {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (φ : A →+ B) (put : Q → I → A) (a b : Q) (i : I) :
    φ (w.assocRow put a b i) = w.assocRow (fun q j => φ (put q j)) a b i := by
  simp only [assocRow, map_add, map_columnEval]

private theorem add_self_zero (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

/-- Every tree-normalized cocycle satisfies the generator associativity rows. -/
theorem assocRow_eq_zero {c : Q → Q → ZMod 2} (hc : IsCentralTwoCocycle c)
    (hz : w.ColumnsNormalized c) (a b : Q) (i : I) : w.assocRow (w.columns c) a b i = 0 := by
  unfold assocRow
  rw [← w.cocycle_eq_columnEval hc hz, ← w.cocycle_eq_columnEval hc hz]
  change c a b + c (a * b) (w.generator i) + c b (w.generator i) +
    c a (b * w.generator i) = 0
  rw [hc.1, add_assoc (c b (w.generator i) + c a (b * w.generator i)), add_self_zero]

/-- The change of lifts that normalizes a pulled-back factor set. -/
def columnGauge {A : Type*} [AddCommMonoid A] (a : MulAut Q) (put : Q → I → A) (b : Q) : A :=
  w.columnEval (fun x i => w.columnEval put (a x) (a (w.generator i))) 1 b

/-- Pull back by an automorphism and restore the tree normalization. -/
def columnAction {A : Type*} [AddCommMonoid A]
    (a : MulAut Q) (put : Q → I → A) (x : Q) (i : I) : A :=
  w.columnEval put (a x) (a (w.generator i)) + w.columnGauge a put x +
    w.columnGauge a put (w.generator i) + w.columnGauge a put (x * w.generator i)

/-- The transported generator entries depend linearly on the original entries. -/
theorem columnAction_add {A : Type*} [AddCommMonoid A] (a : MulAut Q) (x y : Q → I → A) :
    w.columnAction a (x + y) = w.columnAction a x + w.columnAction a y := by
  funext b i
  have hg (q : Q) : w.columnGauge a (x + y) q = w.columnGauge a x q + w.columnGauge a y q := by
    unfold columnGauge
    simp_rw [columnEval_add]
    exact w.columnEval_add (fun u j => w.columnEval x (a u) (a (w.generator j)))
      (fun u j => w.columnEval y (a u) (a (w.generator j))) 1 q
  simp only [columnAction, Pi.add_apply, hg, columnEval_add]
  ac_rfl

/-- Mapping generator entries commutes with pullback and normalization. -/
theorem map_columnAction {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]
    (φ : A →+ B) (a : MulAut Q) (put : Q → I → A) (x : Q) (i : I) :
    φ (w.columnAction a put x i) = w.columnAction a (fun q j => φ (put q j)) x i := by
  simp only [columnAction, columnGauge, map_add, map_columnEval]

private theorem normalizedByGauge_isCocycle (a : MulAut Q) {c : Q → Q → ZMod 2}
    (hc : IsCentralTwoCocycle c) (u : Q → ZMod 2) (h1 : u 1 = 0) :
    IsCentralTwoCocycle (fun x y => c (a x) (a y) + u x + u y + u (x * y)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    dsimp only
    calc
      _ = (c (a x) (a y) + c (a (x * y)) (a z)) +
          (u x + u y + u z + u (x * y * z)) + (u (x * y) + u (x * y)) := by ac_rfl
      _ = (c (a y) (a z) + c (a x) (a (y * z))) +
          (u x + u y + u z + u (x * (y * z))) + (u (y * z) + u (y * z)) := by
        rw [add_self_zero, add_self_zero, mul_assoc, map_mul, map_mul, hc.1]
      _ = _ := by ac_rfl
  · intro q
    simp [h1, hc.2.1, add_self_zero]
  · intro q
    simp [h1, hc.2.2, add_self_zero]

/-- A forward column step on an actual cocycle comes from an isomorphic normalized extension. -/
theorem exists_columnAction (a : MulAut Q) {c : Q → Q → ZMod 2}
    (hc : IsCentralTwoCocycle c) (hz : w.ColumnsNormalized c) :
    ∃ (c' : Q → Q → ZMod 2) (_ : IsCentralTwoCocycle c'), w.ColumnsNormalized c' ∧
      w.columns c' = w.columnAction a (w.columns c) ∧ ∃ u, CentralTwoTransport a c' c u := by
  let u := w.columnGauge a (w.columns c)
  let c' := fun x y => c (a x) (a y) + u x + u y + u (x * y)
  have h1 : u 1 = 0 := w.columnEval_one _ _
  have hg (i : I) : u (w.generator i) = 0 := by
    change w.columnEval _ 1 (w.generator i) = 0
    rw [columnEval_generator, ← w.cocycle_eq_columnEval hc hz, map_one, hc.2.1]
  refine ⟨c', normalizedByGauge_isCocycle a hc u h1, ?_, ?_, u, ?_⟩
  · intro x i hx
    have hstep : u (x * w.generator i) = u x + c (a x) (a (w.generator i)) := by
      unfold u columnGauge
      rw [w.columnEval_step _ _ _ _ hx, one_mul, ← w.cocycle_eq_columnEval hc hz]
    change c (a x) (a (w.generator i)) + u x + u (w.generator i) + u (x * w.generator i) = 0
    rw [hg i, add_zero, hstep, add_comm (c (a x) (a (w.generator i))), add_self_zero]
  · funext x i
    change c (a x) (a (w.generator i)) + u x + u (w.generator i) + u (x * w.generator i) =
      w.columnEval (w.columns c) (a x) (a (w.generator i)) +
        u x + u (w.generator i) + u (x * w.generator i)
    rw [w.cocycle_eq_columnEval hc hz]
  · intro x y
    change c (a x) (a y) + u x + u y + u (x * y) + u (x * y) = u x + u y + c (a x) (a y)
    rw [add_assoc (_ + _ + _), add_self_zero, add_zero]
    ac_rfl

end CentralTwoGeneratorWords

end Erdos1160

/-- info: 'Erdos1160.CentralTwoGeneratorWords.exists_normalized_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CentralTwoGeneratorWords.exists_normalized_coordinates

/-- info: 'Erdos1160.CentralTwoGeneratorWords.cocycle_eq_columnEval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CentralTwoGeneratorWords.cocycle_eq_columnEval

/-- info: 'Erdos1160.CentralTwoGeneratorWords.assocRow_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CentralTwoGeneratorWords.assocRow_eq_zero

/-- info: 'Erdos1160.CentralTwoGeneratorWords.columnAction_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CentralTwoGeneratorWords.columnAction_add

/-- info: 'Erdos1160.CentralTwoGeneratorWords.exists_columnAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.CentralTwoGeneratorWords.exists_columnAction
