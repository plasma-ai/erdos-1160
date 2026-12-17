module

public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod

/-!
# Chart multiplication for central extensions of abelian quotients

Moving three quotient generators into order creates three central commutator terms.
Reducing the three ordered powers adds three more central terms.
-/

@[expose] public section

namespace Erdos1160

private abbrev Coordinates (m n p : ℕ) := Fin m × Fin n × Fin p × Fin 3

private def word {G : Type*} [Group G] {m n p : ℕ} (x y w z : G) (t : Coordinates m n p) : G :=
  x ^ (t.1 : ℕ) * y ^ (t.2.1 : ℕ) * w ^ (t.2.2.1 : ℕ) * z ^ (t.2.2.2 : ℕ)

private def cross (d e f j k i' j' : ℕ) : ℕ :=
  f * (k * j') + (d * (j * i') + e * (k * i'))

private def carries (a b c m n p i j k : ℕ) : ℕ :=
  a * (i / m) + b * (j / n) + c * (k / p)

private def product {m n p : ℕ} (a b c d e f : Fin 3) (u v : Coordinates m n p) :
    Coordinates m n p :=
  let i := (u.1 : ℕ) + v.1
  let j := (u.2.1 : ℕ) + v.2.1
  let k := (u.2.2.1 : ℕ) + v.2.2.1
  let l := carries a b c m n p i j k +
    (cross d e f u.2.1 u.2.2.1 v.1 v.2.1 + ((u.2.2.2 : ℕ) + v.2.2.2))
  (⟨i % m, Nat.mod_lt _ (Nat.zero_lt_of_lt u.1.isLt)⟩,
    ⟨j % n, Nat.mod_lt _ (Nat.zero_lt_of_lt u.2.1.isLt)⟩,
    ⟨k % p, Nat.mod_lt _ (Nat.zero_lt_of_lt u.2.2.1.isLt)⟩,
    ⟨l % 3, Nat.mod_lt _ (by decide)⟩)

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

private theorem move_powers_right {G : Type*} [Group G] (x y z : G)
    (hz : ∀ t, Commute z t) {d : ℕ}
    (h : y * x = z ^ d * x * y) (i j : ℕ) :
    y ^ j * x ^ i = x ^ i * y ^ j * z ^ (d * (j * i)) := by
  rw [move_powers x y (z ^ d) (fun t => (hz t).pow_left d) h i j, ← pow_mul]
  exact ((hz (x ^ i * y ^ j)).pow_left _).eq

private theorem mul_mul_of_swap {G : Type*} [Group G] (a b c d k : G)
    (h : b * c = c * b * k) (hk : Commute k d) :
    (a * b) * (c * d) = (a * c) * (b * d) * k := by
  calc
    (a * b) * (c * d) = a * ((b * c) * d) := by simp only [mul_assoc]
    _ = a * ((c * b) * (k * d)) := by rw [h, mul_assoc (c * b)]
    _ = (a * c) * (b * d) * k := by rw [hk.eq]; simp only [mul_assoc]

private theorem central_collect {G : Type*} [Group G] (a b z : G)
    (hz : ∀ t, Commute z t) (r s : ℕ) :
    (a * z ^ r) * (b * z ^ s) = (a * b) * z ^ (r + s) := by
  rw [((hz b).pow_left r).mul_mul_mul_comm, ← pow_add]

private theorem triple_product {G : Type*} [Group G] (x y w z : G)
    (hz : ∀ t, Commute z t) {d e f : ℕ}
    (hyx : y * x = z ^ d * x * y) (hwx : w * x = z ^ e * x * w)
    (hwy : w * y = z ^ f * y * w) (i j k i' j' k' : ℕ) :
    (x ^ i * y ^ j * w ^ k) * (x ^ i' * y ^ j' * w ^ k') =
      x ^ (i + i') * y ^ (j + j') * w ^ (k + k') * z ^ cross d e f j k i' j' := by
  have hcross : (y ^ j * w ^ k) * x ^ i' =
      x ^ i' * (y ^ j * w ^ k) * z ^ (d * (j * i') + e * (k * i')) := by
    calc
      (y ^ j * w ^ k) * x ^ i' = y ^ j * (x ^ i' * w ^ k * z ^ (e * (k * i'))) := by
        rw [mul_assoc, move_powers_right x w z hz hwx]
      _ = (y ^ j * x ^ i') * w ^ k * z ^ (e * (k * i')) := by simp only [mul_assoc]
      _ = (x ^ i' * y ^ j * z ^ (d * (j * i'))) * w ^ k * z ^ (e * (k * i')) := by
        rw [move_powers_right x y z hz hyx]
      _ = x ^ i' * (y ^ j * w ^ k) * z ^ (d * (j * i') + e * (k * i')) := by
        rw [mul_assoc (x ^ i' * y ^ j), ((hz (w ^ k)).pow_left (d * (j * i'))).eq]
        simp only [pow_add, mul_assoc]
  have hlast := mul_mul_of_swap (y ^ j) (w ^ k) (y ^ j') (w ^ k') (z ^ (f * (k * j')))
    (move_powers_right y w z hz hwy j' k) ((hz _).pow_left _)
  calc
    (x ^ i * y ^ j * w ^ k) * (x ^ i' * y ^ j' * w ^ k') =
        (x ^ i * (y ^ j * w ^ k)) * (x ^ i' * (y ^ j' * w ^ k')) := by
          simp only [mul_assoc]
    _ = (x ^ i * x ^ i') * ((y ^ j * w ^ k) * (y ^ j' * w ^ k')) *
        z ^ (d * (j * i') + e * (k * i')) :=
          mul_mul_of_swap _ _ _ _ _ hcross ((hz _).pow_left _)
    _ = x ^ (i + i') * y ^ (j + j') * w ^ (k + k') * z ^ cross d e f j k i' j' := by
      rw [hlast]
      simp only [cross, pow_add, mul_assoc]

private theorem pow_reduce {G : Type*} [Group G] (x z : G) {m a : ℕ}
    (hx : x ^ m = z ^ a) (i : ℕ) : x ^ i = x ^ (i % m) * z ^ (a * (i / m)) := by
  calc
    x ^ i = x ^ (i % m + m * (i / m)) := by rw [Nat.mod_add_div]
    _ = x ^ (i % m) * z ^ (a * (i / m)) := by rw [pow_add, pow_mul, hx, pow_mul]

private theorem word_product {G : Type*} [Group G] {m n p : ℕ} (a b c d e f : Fin 3)
    (x y w z : G) (hz : ∀ t, Commute z t) (hz3 : z ^ 3 = 1)
    (hx : x ^ m = z ^ (a : ℕ)) (hy : y ^ n = z ^ (b : ℕ)) (hw : w ^ p = z ^ (c : ℕ))
    (hyx : y * x = z ^ (d : ℕ) * x * y) (hwx : w * x = z ^ (e : ℕ) * x * w)
    (hwy : w * y = z ^ (f : ℕ) * y * w) (u v : Coordinates m n p) :
    word x y w z u * word x y w z v = word x y w z (product a b c d e f u v) := by
  let i := (u.1 : ℕ) + v.1
  let j := (u.2.1 : ℕ) + v.2.1
  let k := (u.2.2.1 : ℕ) + v.2.2.1
  let r := cross d e f u.2.1 u.2.2.1 v.1 v.2.1 + ((u.2.2.2 : ℕ) + v.2.2.2)
  let s := carries a b c m n p i j k + r
  have hzmod : z ^ s = z ^ (s % 3) := by
    simpa only [pow_zero, Nat.zero_mul, mul_one] using
      pow_reduce z z (m := 3) (a := 0) (by simpa only [pow_zero] using hz3) s
  rw [word, word, central_collect _ _ _ hz, triple_product x y w z hz hyx hwx hwy,
    mul_assoc, ← pow_add]
  change x ^ i * y ^ j * w ^ k * z ^ r = x ^ (i % m) * y ^ (j % n) * w ^ (k % p) * z ^ (s % 3)
  rw [← hzmod, pow_reduce x z hx i, pow_reduce y z hy j, pow_reduce w z hw k,
    central_collect _ _ _ hz, central_collect _ _ _ hz, mul_assoc, ← pow_add]
  rfl

/-- Two bijective charts with the same power and commutator data give isomorphic groups. -/
theorem orderEightyOne_mulEquiv_of_abelian_chart {G H : Type*} [Group G] [Group H]
    {m n p : ℕ} (a b c d e f : Fin 3) (x y w z : G) (x' y' w' z' : H)
    (hz : ∀ t, Commute z t) (hz3 : z ^ 3 = 1)
    (hx : x ^ m = z ^ (a : ℕ)) (hy : y ^ n = z ^ (b : ℕ)) (hw : w ^ p = z ^ (c : ℕ))
    (hyx : y * x = z ^ (d : ℕ) * x * y) (hwx : w * x = z ^ (e : ℕ) * x * w)
    (hwy : w * y = z ^ (f : ℕ) * y * w)
    (hbij : Function.Bijective (fun t : Fin m × Fin n × Fin p × Fin 3 =>
      x ^ (t.1 : ℕ) * y ^ (t.2.1 : ℕ) * w ^ (t.2.2.1 : ℕ) * z ^ (t.2.2.2 : ℕ)))
    (hz' : ∀ t, Commute z' t) (hz3' : z' ^ 3 = 1)
    (hx' : x' ^ m = z' ^ (a : ℕ)) (hy' : y' ^ n = z' ^ (b : ℕ)) (hw' : w' ^ p = z' ^ (c : ℕ))
    (hyx' : y' * x' = z' ^ (d : ℕ) * x' * y') (hwx' : w' * x' = z' ^ (e : ℕ) * x' * w')
    (hwy' : w' * y' = z' ^ (f : ℕ) * y' * w')
    (hbij' : Function.Bijective (fun t : Fin m × Fin n × Fin p × Fin 3 =>
      x' ^ (t.1 : ℕ) * y' ^ (t.2.1 : ℕ) * w' ^ (t.2.2.1 : ℕ) * z' ^ (t.2.2.2 : ℕ))) :
    Nonempty (G ≃* H) := by
  change Function.Bijective (word x y w z : Coordinates m n p → G) at hbij
  change Function.Bijective (word x' y' w' z' : Coordinates m n p → H) at hbij'
  let E := Equiv.ofBijective _ hbij
  let E' := Equiv.ofBijective _ hbij'
  let F := E.symm.trans E'
  have hF (u : Coordinates m n p) : F (word x y w z u) = word x' y' w' z' u := by
    change E' (E.symm (E u)) = E' u
    rw [E.symm_apply_apply]
  refine ⟨{ F with map_mul' := ?_ }⟩
  intro g h
  obtain ⟨u, rfl⟩ := hbij.2 g
  obtain ⟨v, rfl⟩ := hbij.2 h
  change F (word x y w z u * word x y w z v) = F (word x y w z u) * F (word x y w z v)
  rw [word_product a b c d e f x y w z hz hz3 hx hy hw hyx hwx hwy, hF, hF, hF,
    word_product a b c d e f x' y' w' z' hz' hz3' hx' hy' hw' hyx' hwx' hwy']

end Erdos1160

/--
info: 'Erdos1160.orderEightyOne_mulEquiv_of_abelian_chart' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.orderEightyOne_mulEquiv_of_abelian_chart
