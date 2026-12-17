module

public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Prod
import Erdos1160.ClassThreeRawMove

/-!
# Coordinates for central extensions of nonabelian groups of order twenty-seven

The four ordered generators form a chart. The last generator is central, and the
third commutes with the first two up to powers of the last. The cube and
commutation relations determine multiplication in the chart.
-/

@[expose] public section

namespace Erdos1160

/-- The coordinate word of the four generators. -/
def orderEightyOneWord {G : Type*} [Group G] (x y z w : G)
    (u : Fin 3 × Fin 3 × Fin 3 × Fin 3) : G :=
  x ^ (u.1 : ℕ) * y ^ (u.2.1 : ℕ) * z ^ (u.2.2.1 : ℕ) * w ^ (u.2.2.2 : ℕ)

/-- The relations of a chart over a normalized nonabelian order-twenty-seven quotient. -/
structure orderEightyOneChartRel {G : Type*} [Group G] (a : Fin 2) (b c p q : Fin 3)
    (x y z w : G) : Prop where
  central : ∀ t : G, Commute w t
  xCube : x ^ 3 = z ^ (a : ℕ) * w ^ (b : ℕ)
  yCube : y ^ 3 = w ^ (c : ℕ)
  zCube : z ^ 3 = 1
  wCube : w ^ 3 = 1
  yx : y * x = x * y * z
  zx : z * x = x * z * w ^ (p : ℕ)
  zy : z * y = y * z * w ^ (q : ℕ)

private abbrev Coordinates := Fin 3 × Fin 3 × Fin 3 × Fin 3

private def residue (n : ℕ) : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by decide)⟩

private def correction (p q j k i' j' : ℕ) : ℕ :=
  p * j * triangular i' + q * i' * triangular j +
    (p * i' * k + q * j' * (i' * j + k))

private def product (a : Fin 2) (b c p q : Fin 3) (u v : Coordinates) : Coordinates :=
  let i := (u.1 : ℕ)
  let j := (u.2.1 : ℕ)
  let k := (u.2.2.1 : ℕ)
  let i' := (v.1 : ℕ)
  let j' := (v.2.1 : ℕ)
  let k' := (v.2.2.1 : ℕ)
  let I := i + i'
  let J := j + j'
  let K := i' * j + k + k' + (a : ℕ) * (I / 3)
  let L := correction p q j k i' j' + ((u.2.2.2 : ℕ) + v.2.2.2) +
    ((b : ℕ) * (I / 3) + (q : ℕ) * J * ((a : ℕ) * (I / 3)) + (c : ℕ) * (J / 3))
  (residue I, residue J, residue K, residue L)

private theorem collect_powers {G : Type*} [Group G] {a : Fin 2} {b c p q : Fin 3}
    {x y z w : G} (h : orderEightyOneChartRel a b c p q x y z w)
    (i j k i' j' k' : ℕ) :
    (x ^ i * y ^ j * z ^ k) * (x ^ i' * y ^ j' * z ^ k') =
      x ^ (i + i') * y ^ (j + j') * z ^ (i' * j + k + k') *
        w ^ (correction p q j k i' j') := by
  let m := i' * j + k
  let u := (p : ℕ) * i' * k
  let v := (p : ℕ) * j * triangular i' + (q : ℕ) * i' * triangular j
  let d := (q : ℕ) * j' * m
  have h₁ := centralSwapPowers h.central h.zx i' k
  have h₂ := classThreeSwapPowers h.central h.yx h.zx h.zy i' j
  have h₃ := centralSwapPowers h.central h.zy j' m
  change z ^ k * x ^ i' = x ^ i' * z ^ k * w ^ u at h₁
  change y ^ j * x ^ i' = x ^ i' * y ^ j * z ^ (i' * j) * w ^ v at h₂
  change z ^ m * y ^ j' = y ^ j' * z ^ m * w ^ d at h₃
  calc
    (x ^ i * y ^ j * z ^ k) * (x ^ i' * y ^ j' * z ^ k') =
        (x ^ i * y ^ j) * (z ^ k * x ^ i') * (y ^ j' * z ^ k') := by
          simp only [mul_assoc]
    _ = (x ^ i * (y ^ j * x ^ i') * z ^ k) * w ^ u * (y ^ j' * z ^ k') := by
      rw [h₁]
      simp only [mul_assoc]
    _ = (x ^ i * (y ^ j * x ^ i') * z ^ k) * (y ^ j' * z ^ k') * w ^ u :=
      ((h.central _).pow_left u).right_comm _
    _ = (x ^ i * (x ^ i' * y ^ j * z ^ (i' * j)) * w ^ v) *
          (z ^ k * (y ^ j' * z ^ k')) * w ^ u := by
      rw [h₂]
      simp only [mul_assoc]
    _ = (x ^ i * (x ^ i' * y ^ j * z ^ (i' * j))) *
          (z ^ k * (y ^ j' * z ^ k')) * w ^ v * w ^ u := by
      rw [((h.central _).pow_left v).right_comm]
    _ = (x ^ (i + i') * y ^ j) * (z ^ m * y ^ j') * z ^ k' * w ^ v * w ^ u := by
      simp only [m, pow_add, mul_assoc]
    _ = (x ^ (i + i') * (y ^ j * y ^ j') * z ^ m) * w ^ d * z ^ k' * w ^ v * w ^ u := by
      rw [h₃]
      simp only [mul_assoc]
    _ = (x ^ (i + i') * (y ^ j * y ^ j') * z ^ m) * z ^ k' * w ^ d * w ^ v * w ^ u := by
      rw [((h.central _).pow_left d).right_comm]
    _ = x ^ (i + i') * y ^ (j + j') * z ^ (i' * j + k + k') *
          w ^ (correction p q j k i' j') := by
      have hw : w ^ d * w ^ v * w ^ u = w ^ (correction p q j k i' j') := by
        rw [← pow_add w, ← pow_add w]
        congr 1
        simp only [d, v, u, m, correction]
        ac_rfl
      calc
        _ = (x ^ (i + i') * (y ^ j * y ^ j') * z ^ m * z ^ k') *
            (w ^ d * w ^ v * w ^ u) := by
          simp only [mul_assoc]
        _ = _ := by
          rw [hw]
          simp only [m, pow_add, mul_assoc]

private theorem reduce_power {G : Type*} [Group G] {x t : G}
    (h : x ^ 3 = t) (n : ℕ) :
    x ^ n = x ^ (n % 3) * t ^ (n / 3) := by
  calc
    x ^ n = x ^ (n % 3 + 3 * (n / 3)) := by rw [Nat.mod_add_div]
    _ = x ^ (n % 3) * t ^ (n / 3) := by rw [pow_add, pow_mul, h]

private theorem reduce_word {G : Type*} [Group G] {a : Fin 2} {b c p q : Fin 3}
    {x y z w : G} (h : orderEightyOneChartRel a b c p q x y z w)
    (i j k l : ℕ) :
    x ^ i * y ^ j * z ^ k * w ^ l =
      x ^ (i % 3) * y ^ (j % 3) * z ^ ((k + (a : ℕ) * (i / 3)) % 3) *
        w ^ ((l + ((b : ℕ) * (i / 3) + (q : ℕ) * j * ((a : ℕ) * (i / 3)) +
          (c : ℕ) * (j / 3))) % 3) := by
  let s := (a : ℕ) * (i / 3)
  let t := (b : ℕ) * (i / 3)
  let u := (q : ℕ) * j * s
  let v := (c : ℕ) * (j / 3)
  have hx : x ^ i = x ^ (i % 3) * (z ^ s * w ^ t) := by
    have hcomm : Commute (z ^ (a : ℕ)) (w ^ (b : ℕ)) := (h.central z).symm.pow_pow _ _
    rw [reduce_power h.xCube i, hcomm.mul_pow, ← pow_mul, ← pow_mul]
  have hy : y ^ j = y ^ (j % 3) * w ^ v := by
    rw [reduce_power h.yCube j, ← pow_mul]
  have hm : z ^ s * y ^ j = y ^ j * z ^ s * w ^ u :=
    centralSwapPowers h.central h.zy j s
  have hzmod (n : ℕ) : z ^ n = z ^ (n % 3) := by
    rw [reduce_power h.zCube n, one_pow, mul_one]
  have hwmod (n : ℕ) : w ^ n = w ^ (n % 3) := by
    rw [reduce_power h.wCube n, one_pow, mul_one]
  calc
    x ^ i * y ^ j * z ^ k * w ^ l =
        x ^ (i % 3) * z ^ s * w ^ t * y ^ j * z ^ k * w ^ l := by
          rw [hx]
          simp only [mul_assoc]
    _ = x ^ (i % 3) * (z ^ s * y ^ j) * w ^ t * z ^ k * w ^ l := by
      rw [((h.central _).pow_left t).right_comm]
      simp only [mul_assoc]
    _ = x ^ (i % 3) * y ^ j * z ^ s * w ^ (u + t) * z ^ k * w ^ l := by
      rw [hm, pow_add]
      simp only [mul_assoc]
    _ = x ^ (i % 3) * y ^ j * z ^ (s + k) * w ^ (u + t) * w ^ l := by
      rw [((h.central _).pow_left (u + t)).right_comm, pow_add z]
      simp only [mul_assoc]
    _ = x ^ (i % 3) * y ^ (j % 3) * w ^ v * z ^ (s + k) * w ^ (u + t) * w ^ l := by
      rw [hy]
      simp only [mul_assoc]
    _ = x ^ (i % 3) * y ^ (j % 3) * z ^ (s + k) * w ^ (v + (u + t) + l) := by
      rw [((h.central _).pow_left v).right_comm, pow_add w (v + (u + t)) l, pow_add w v (u + t)]
      simp only [mul_assoc]
    _ = x ^ (i % 3) * y ^ (j % 3) * z ^ ((k + s) % 3) *
          w ^ ((l + (t + u + v)) % 3) := by
      have hexp : v + (u + t) + l = l + (t + u + v) := by ac_rfl
      rw [hzmod (s + k), hwmod (v + (u + t) + l), Nat.add_comm s k, hexp]

private theorem word_product {G : Type*} [Group G] {a : Fin 2} {b c p q : Fin 3}
    {x y z w : G} (h : orderEightyOneChartRel a b c p q x y z w) (u v : Coordinates) :
    orderEightyOneWord x y z w u * orderEightyOneWord x y z w v =
      orderEightyOneWord x y z w (product a b c p q u v) := by
  let i := (u.1 : ℕ)
  let j := (u.2.1 : ℕ)
  let k := (u.2.2.1 : ℕ)
  let l := (u.2.2.2 : ℕ)
  let i' := (v.1 : ℕ)
  let j' := (v.2.1 : ℕ)
  let k' := (v.2.2.1 : ℕ)
  let l' := (v.2.2.2 : ℕ)
  change (x ^ i * y ^ j * z ^ k * w ^ l) * (x ^ i' * y ^ j' * z ^ k' * w ^ l') = _
  rw [((h.central _).pow_left l).mul_mul_mul_comm, collect_powers h, ← pow_add w]
  rw [mul_assoc _ (w ^ (correction p q j k i' j')) (w ^ (l + l')), ← pow_add w]
  exact reduce_word h _ _ _ _

/-- Groups with the same chart parameters are isomorphic when both charts are bijective. -/
theorem orderEightyOne_mulEquiv_of_chart {G H : Type*} [Group G] [Group H]
    (a : Fin 2) (b c p q : Fin 3) (x y z w : G) (x' y' z' w' : H)
    (h : orderEightyOneChartRel a b c p q x y z w)
    (hbij : Function.Bijective (orderEightyOneWord x y z w))
    (h' : orderEightyOneChartRel a b c p q x' y' z' w')
    (hbij' : Function.Bijective (orderEightyOneWord x' y' z' w')) : Nonempty (G ≃* H) := by
  let e := Equiv.ofBijective _ hbij
  let e' := Equiv.ofBijective _ hbij'
  let f := e.symm.trans e'
  have hf (u : Coordinates) : f (orderEightyOneWord x y z w u) =
      orderEightyOneWord x' y' z' w' u := by
    change e' (e.symm (e u)) = e' u
    rw [e.symm_apply_apply]
  refine ⟨{ f with map_mul' := ?_ }⟩
  intro g g'
  obtain ⟨u, rfl⟩ := hbij.2 g
  obtain ⟨v, rfl⟩ := hbij.2 g'
  change f (orderEightyOneWord x y z w u * orderEightyOneWord x y z w v) =
    f (orderEightyOneWord x y z w u) * f (orderEightyOneWord x y z w v)
  rw [word_product h, hf, hf, hf, word_product h']

/-- info: 'Erdos1160.orderEightyOne_mulEquiv_of_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms orderEightyOne_mulEquiv_of_chart

end Erdos1160
