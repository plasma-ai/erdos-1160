module

public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod

/-!
# Multiplication for the order twenty-seven group charts

The commutator supplies a central third coordinate. Moving powers of the
two generators past one another and reducing their cubes determines the
multiplication in a chart from two cube parameters.
-/

@[expose] public section

namespace Erdos1160

/-- The group element described by the three coordinates of a chart. -/
def orderTwentySevenWord {G : Type*} [Group G] (x y z : G) (t : Fin 3 × Fin 3 × Fin 3) : G :=
  x ^ (t.1 : ℕ) * y ^ (t.2.1 : ℕ) * z ^ (t.2.2 : ℕ)

/-- Multiply coordinates using the cube parameters and the central commutator. -/
def orderTwentySevenProduct (a b : Fin 3) (u v : Fin 3 × Fin 3 × Fin 3) :
    Fin 3 × Fin 3 × Fin 3 :=
  let i := (u.1 : ℕ) + v.1
  let j := (u.2.1 : ℕ) + v.2.1
  let k := (a : ℕ) * (i / 3) + (b : ℕ) * (j / 3) +
    ((u.2.1 : ℕ) * v.1 + ((u.2.2 : ℕ) + v.2.2))
  ⟨⟨i % 3, Nat.mod_lt _ (by decide)⟩, ⟨j % 3, Nat.mod_lt _ (by decide)⟩,
    ⟨k % 3, Nat.mod_lt _ (by decide)⟩⟩

private theorem move_powers {G : Type*} [Group G] (x y z : G) (hz : ∀ t, Commute z t)
    (hxy : y * x = z * x * y) (i j : ℕ) :
    y ^ j * x ^ i = z ^ (j * i) * (x ^ i * y ^ j) := by
  have hyx : SemiconjBy y x (z * x) := hxy
  have hstep : y * x ^ i = z ^ i * (x ^ i * y) := by
    simpa only [(hz x).mul_pow, mul_assoc] using (hyx.pow_right i).eq
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      y ^ (j + 1) * x ^ i = y ^ j * (y * x ^ i) := by rw [pow_succ, mul_assoc]
      _ = y ^ j * (z ^ i * (x ^ i * y)) := by rw [hstep]
      _ = z ^ i * ((y ^ j * x ^ i) * y) := by
        rw [((hz (y ^ j)).pow_left i).symm.left_comm, mul_assoc (y ^ j)]
      _ = z ^ i * ((z ^ (j * i) * (x ^ i * y ^ j)) * y) := by rw [ih]
      _ = z ^ (i + j * i) * (x ^ i * (y ^ j * y)) := by simp only [pow_add, mul_assoc]
      _ = z ^ ((j + 1) * i) * (x ^ i * y ^ (j + 1)) := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (j * i) i, pow_succ y]

private theorem word_product_raw {G : Type*} [Group G] (x y z : G) (hz : ∀ t, Commute z t)
    (hxy : y * x = z * x * y) (i j k i' j' k' : ℕ) :
    (x ^ i * y ^ j * z ^ k) * (x ^ i' * y ^ j' * z ^ k') =
      x ^ (i + i') * y ^ (j + j') * z ^ (j * i' + (k + k')) := by
  have hmove : (x ^ i * y ^ j) * (x ^ i' * y ^ j') =
      z ^ (j * i') * (x ^ (i + i') * y ^ (j + j')) := by
    calc
      (x ^ i * y ^ j) * (x ^ i' * y ^ j') = x ^ i * ((y ^ j * x ^ i') * y ^ j') := by
        simp only [mul_assoc]
      _ = x ^ i * (z ^ (j * i') * (x ^ i' * (y ^ j * y ^ j'))) := by
        rw [move_powers x y z hz hxy]
        simp only [mul_assoc]
      _ = z ^ (j * i') * (x ^ (i + i') * y ^ (j + j')) := by
        rw [((hz (x ^ i)).pow_left (j * i')).symm.left_comm]
        simp only [pow_add, mul_assoc]
  calc
    (x ^ i * y ^ j * z ^ k) * (x ^ i' * y ^ j' * z ^ k') =
        (x ^ i * y ^ j) * (x ^ i' * y ^ j') * (z ^ k * z ^ k') :=
          ((hz (x ^ i' * y ^ j')).pow_left k).mul_mul_mul_comm _ _
    _ = (z ^ (j * i') * (x ^ (i + i') * y ^ (j + j'))) * (z ^ k * z ^ k') := by rw [hmove]
    _ = x ^ (i + i') * y ^ (j + j') * z ^ (j * i' + (k + k')) := by
      rw [((hz (x ^ (i + i') * y ^ (j + j'))).pow_left (j * i')).eq]
      simp only [pow_add, mul_assoc]

private theorem pow_reduce_by_cube {G : Type*} [Group G] (x z : G) {a : ℕ}
    (hx : x ^ 3 = z ^ a) (n : ℕ) : x ^ n = x ^ (n % 3) * z ^ (a * (n / 3)) := by
  calc x ^ n = x ^ (n % 3 + 3 * (n / 3)) := by rw [Nat.mod_add_div]
    _ = x ^ (n % 3) * z ^ (a * (n / 3)) := by rw [pow_add, pow_mul, hx, pow_mul]

private theorem word_product {G : Type*} [Group G] (a b : Fin 3) (x y z : G)
    (hz : ∀ t, Commute z t) (hz3 : z ^ 3 = 1) (hx : x ^ 3 = z ^ (a : ℕ))
    (hy : y ^ 3 = z ^ (b : ℕ)) (hxy : y * x = z * x * y) (u v : Fin 3 × Fin 3 × Fin 3) :
    orderTwentySevenWord x y z u * orderTwentySevenWord x y z v =
      orderTwentySevenWord x y z (orderTwentySevenProduct a b u v) := by
  rw [orderTwentySevenWord, orderTwentySevenWord, word_product_raw x y z hz hxy]
  let i := (u.1 : ℕ) + v.1
  let j := (u.2.1 : ℕ) + v.2.1
  let m := (u.2.1 : ℕ) * v.1 + ((u.2.2 : ℕ) + v.2.2)
  let k := (a : ℕ) * (i / 3) + (b : ℕ) * (j / 3) + m
  change x ^ i * y ^ j * z ^ m = x ^ (i % 3) * y ^ (j % 3) * z ^ (k % 3)
  have hzmod : z ^ k = z ^ (k % 3) := by
    simpa only [pow_zero, Nat.zero_mul, mul_one] using pow_reduce_by_cube z z (a := 0)
      (by simpa only [pow_zero] using hz3) k
  calc
    x ^ i * y ^ j * z ^ m =
        (x ^ (i % 3) * z ^ ((a : ℕ) * (i / 3))) * (y ^ (j % 3) * z ^ ((b : ℕ) * (j / 3))) * z ^ m := by
          rw [pow_reduce_by_cube x z hx i, pow_reduce_by_cube y z hy j]
    _ = x ^ (i % 3) * y ^ (j % 3) * (z ^ ((a : ℕ) * (i / 3)) * z ^ ((b : ℕ) * (j / 3))) * z ^ m := by
      rw [((hz (y ^ (j % 3))).pow_left ((a : ℕ) * (i / 3))).mul_mul_mul_comm]
    _ = x ^ (i % 3) * y ^ (j % 3) * z ^ (k % 3) := by
      rw [← hzmod]
      simp only [k, pow_add, mul_assoc]

/-- Two bijective coordinate charts with the same cube parameters give isomorphic groups. -/
theorem orderTwentySeven_mulEquiv_of_chart {G H : Type*} [Group G] [Group H] (a b : Fin 3)
    (x y z : G) (x' y' z' : H) (hz : ∀ t, Commute z t) (hz3 : z ^ 3 = 1)
    (hx : x ^ 3 = z ^ (a : ℕ)) (hy : y ^ 3 = z ^ (b : ℕ)) (hxy : y * x = z * x * y)
    (hbij : Function.Bijective (orderTwentySevenWord x y z)) (hz' : ∀ t, Commute z' t)
    (hz3' : z' ^ 3 = 1) (hx' : x' ^ 3 = z' ^ (a : ℕ)) (hy' : y' ^ 3 = z' ^ (b : ℕ))
    (hxy' : y' * x' = z' * x' * y') (hbij' : Function.Bijective (orderTwentySevenWord x' y' z')) :
    Nonempty (G ≃* H) := by
  let e := Equiv.ofBijective _ hbij
  let e' := Equiv.ofBijective _ hbij'
  let f := e.symm.trans e'
  have hf (u : Fin 3 × Fin 3 × Fin 3) : f (orderTwentySevenWord x y z u) =
      orderTwentySevenWord x' y' z' u := by
    change e' (e.symm (e u)) = e' u
    rw [e.symm_apply_apply]
  refine ⟨{ f with map_mul' := ?_ }⟩
  intro g h
  obtain ⟨u, rfl⟩ := hbij.2 g
  obtain ⟨v, rfl⟩ := hbij.2 h
  change f (orderTwentySevenWord x y z u * orderTwentySevenWord x y z v) =
    f (orderTwentySevenWord x y z u) * f (orderTwentySevenWord x y z v)
  rw [word_product a b x y z hz hz3 hx hy hxy, hf, hf, hf, word_product a b x' y' z' hz' hz3' hx' hy' hxy']

/-- info: 'Erdos1160.orderTwentySeven_mulEquiv_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.orderTwentySeven_mulEquiv_of_chart

private abbrev OrderTwentySevenCoordinates := Fin 3 × Fin 3 × Fin 3

/-- Raise a coordinate to a natural power using chart multiplication. -/
def orderTwentySevenCoordinatePow (a b : Fin 3) (u : Fin 3 × Fin 3 × Fin 3) :
    ℕ → Fin 3 × Fin 3 × Fin 3
  | 0 => (0, 0, 0)
  | n + 1 => orderTwentySevenProduct a b (orderTwentySevenCoordinatePow a b u n) u

private theorem word_coordinate_pow {G : Type*} [Group G] (a b : Fin 3) (x y z : G)
    (hz : ∀ t, Commute z t) (hz3 : z ^ 3 = 1) (hx : x ^ 3 = z ^ (a : ℕ))
    (hy : y ^ 3 = z ^ (b : ℕ)) (hxy : y * x = z * x * y)
    (u : OrderTwentySevenCoordinates) (n : ℕ) :
    orderTwentySevenWord x y z (orderTwentySevenCoordinatePow a b u n) =
      orderTwentySevenWord x y z u ^ n := by
  induction n with
  | zero => simp [orderTwentySevenCoordinatePow, orderTwentySevenWord]
  | succ n ih =>
    rw [orderTwentySevenCoordinatePow, ← word_product a b x y z hz hz3 hx hy hxy,
      ih, pow_succ]

private def normalizedFirst (a b : Fin 3) : OrderTwentySevenCoordinates :=
  if a = 0 ∧ b ≠ 0 then (0, 1, 0) else (1, 0, 0)

private def normalizedSecond (a b : Fin 3) : OrderTwentySevenCoordinates :=
  let minusB : Fin 3 := ⟨(3 - (b : ℕ)) % 3, Nat.mod_lt _ (by decide)⟩
  if a = 0 then
    if b = 0 then (0, 1, 0) else (minusB, 0, 0)
  else
    (minusB, a, 0)

private def normalizedCentralExponent (a b : Fin 3) : Fin 3 :=
  if a = 0 then
    if b = 0 then 1 else b
  else
    a

private def normalizedThird (a b : Fin 3) : OrderTwentySevenCoordinates :=
  (0, 0, normalizedCentralExponent a b)

private def normalizedParameter (a b : Fin 3) : Fin 2 :=
  if a = 0 ∧ b = 0 then 0 else 1

private def normalizedWord (a b : Fin 3) (u : OrderTwentySevenCoordinates) :
    OrderTwentySevenCoordinates :=
  orderTwentySevenProduct a b
    (orderTwentySevenProduct a b
      (orderTwentySevenCoordinatePow a b (normalizedFirst a b) (u.1 : ℕ))
      (orderTwentySevenCoordinatePow a b (normalizedSecond a b) (u.2.1 : ℕ)))
    (orderTwentySevenCoordinatePow a b (normalizedThird a b) (u.2.2 : ℕ))

private theorem normalized_relations : ∀ a b : Fin 3,
    let u := normalizedFirst a b
    let v := normalizedSecond a b
    let w := normalizedThird a b
    orderTwentySevenCoordinatePow a b w 3 = (0, 0, 0) ∧
    orderTwentySevenCoordinatePow a b u 3 =
      orderTwentySevenCoordinatePow a b w (normalizedParameter a b : ℕ) ∧
    orderTwentySevenCoordinatePow a b v 3 = (0, 0, 0) ∧
    orderTwentySevenProduct a b v u =
      orderTwentySevenProduct a b (orderTwentySevenProduct a b w u) v := by
  decide +kernel

private theorem normalized_bijective : ∀ a b : Fin 3, Function.Bijective (normalizedWord a b) := by
  decide +kernel

/-- Changing generators reduces every bijective chart to one of two cube parameters. -/
theorem orderTwentySeven_normalized_chart {G : Type*} [Group G] (a b : Fin 3) (x y z : G)
    (hz : ∀ t, Commute z t) (hz3 : z ^ 3 = 1) (hx : x ^ 3 = z ^ (a : ℕ))
    (hy : y ^ 3 = z ^ (b : ℕ)) (hxy : y * x = z * x * y)
    (hbij : Function.Bijective (orderTwentySevenWord x y z)) :
    ∃ (c : Fin 2) (x' y' z' : G), (∀ t, Commute z' t) ∧ z' ^ 3 = 1 ∧
      x' ^ 3 = z' ^ (c : ℕ) ∧ y' ^ 3 = 1 ∧ y' * x' = z' * x' * y' ∧
      Function.Bijective (orderTwentySevenWord x' y' z') := by
  let e := orderTwentySevenWord x y z
  have hmul (u v : OrderTwentySevenCoordinates) :
      e (orderTwentySevenProduct a b u v) = e u * e v :=
    (word_product a b x y z hz hz3 hx hy hxy u v).symm
  have hpow (u : OrderTwentySevenCoordinates) (n : ℕ) :
      e (orderTwentySevenCoordinatePow a b u n) = e u ^ n :=
    word_coordinate_pow a b x y z hz hz3 hx hy hxy u n
  have hone : e (0, 0, 0) = 1 := by simp [e, orderTwentySevenWord]
  let u := normalizedFirst a b
  let v := normalizedSecond a b
  let w := normalizedThird a b
  have hcentral (t : G) : Commute (e w) t := by
    simpa [e, w, normalizedThird, orderTwentySevenWord] using
      (hz t).pow_left (normalizedCentralExponent a b : ℕ)
  rcases normalized_relations a b with ⟨hz'3, hx'3, hy'3, hxy'⟩
  refine ⟨normalizedParameter a b, e u, e v, e w, hcentral, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hpow, hone] using congrArg e hz'3
  · simpa only [hpow] using congrArg e hx'3
  · simpa only [hpow, hone] using congrArg e hy'3
  · simpa only [hmul] using congrArg e hxy'
  · have hword : orderTwentySevenWord (e u) (e v) (e w) = e ∘ normalizedWord a b := by
      funext t
      simp only [Function.comp_apply, normalizedWord, hmul, hpow, orderTwentySevenWord, u, v, w]
    rw [hword]
    exact hbij.comp (normalized_bijective a b)

/-- info: 'Erdos1160.orderTwentySeven_normalized_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.orderTwentySeven_normalized_chart

end Erdos1160
