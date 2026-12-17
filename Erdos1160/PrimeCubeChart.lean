module

public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Algebra.Group.Equiv.Defs
import all Erdos1160.OrderTwentySevenChart

/-!
# Coordinates for an elementary abelian quotient of order `p ^ 2`

Three residues determine such a central extension: the two generator
powers and the commutator. The multiplication reduces to the same
central power collection used for order twenty-seven.
-/

@[expose] public section

namespace Erdos1160

/-- Evaluate a word with the two quotient coordinates and one kernel coordinate. -/
def primeCubeWord {p : ℕ} {G : Type*} [Group G] (x y z : G) (u : Fin p × Fin p × Fin p) : G :=
  x ^ (u.1 : ℕ) * y ^ (u.2.1 : ℕ) * z ^ (u.2.2 : ℕ)

/-- A marked central extension with its three power and commutator residues. -/
structure PrimeCubeChart (p : ℕ) (a b c : Fin p) (G : Type*) [Group G] where
  x : G
  y : G
  z : G
  central : ∀ t, Commute z t
  kernelPower : z ^ p = 1
  firstPower : x ^ p = z ^ (a : ℕ)
  secondPower : y ^ p = z ^ (b : ℕ)
  exchange : y * x = z ^ (c : ℕ) * x * y
  bijective : Function.Bijective (primeCubeWord (p := p) x y z)

private def primeCubeProduct {p : ℕ} (hp : 0 < p) (a b c : Fin p)
    (u v : Fin p × Fin p × Fin p) : Fin p × Fin p × Fin p :=
  let i := (u.1 : ℕ) + v.1
  let j := (u.2.1 : ℕ) + v.2.1
  let t := (a : ℕ) * (i / p) + (b : ℕ) * (j / p) +
    ((c : ℕ) * ((u.2.1 : ℕ) * v.1) + ((u.2.2 : ℕ) + v.2.2))
  (⟨i % p, Nat.mod_lt _ hp⟩, ⟨j % p, Nat.mod_lt _ hp⟩, ⟨t % p, Nat.mod_lt _ hp⟩)

private theorem prime_cube_word_product_raw {G : Type*} [Group G] (x y z : G) (c : ℕ)
    (hz : ∀ t, Commute z t) (hxy : y * x = z ^ c * x * y) (i j k i' j' k' : ℕ) :
    (x ^ i * y ^ j * z ^ k) * (x ^ i' * y ^ j' * z ^ k') =
      x ^ (i + i') * y ^ (j + j') * z ^ (c * (j * i') + (k + k')) := by
  have hmove : (x ^ i * y ^ j) * (x ^ i' * y ^ j') =
      z ^ (c * (j * i')) * (x ^ (i + i') * y ^ (j + j')) := by
    calc
      (x ^ i * y ^ j) * (x ^ i' * y ^ j') = x ^ i * ((y ^ j * x ^ i') * y ^ j') := by
        simp only [mul_assoc]
      _ = x ^ i * (z ^ (c * (j * i')) * (x ^ i' * (y ^ j * y ^ j'))) := by
        rw [move_powers x y (z ^ c) (fun t => (hz t).pow_left c) hxy]
        simp only [← pow_mul, mul_assoc]
      _ = z ^ (c * (j * i')) * (x ^ (i + i') * y ^ (j + j')) := by
        rw [((hz (x ^ i)).pow_left _).symm.left_comm]
        simp only [pow_add, mul_assoc]
  calc
    (x ^ i * y ^ j * z ^ k) * (x ^ i' * y ^ j' * z ^ k') =
        (x ^ i * y ^ j) * (x ^ i' * y ^ j') * (z ^ k * z ^ k') :=
          ((hz (x ^ i' * y ^ j')).pow_left k).mul_mul_mul_comm _ _
    _ = (z ^ (c * (j * i')) * (x ^ (i + i') * y ^ (j + j'))) * (z ^ k * z ^ k') := by rw [hmove]
    _ = x ^ (i + i') * y ^ (j + j') * z ^ (c * (j * i') + (k + k')) := by
      rw [((hz (x ^ (i + i') * y ^ (j + j'))).pow_left _).eq]
      simp only [pow_add, mul_assoc]

private theorem pow_reduce_by_kernel_power {G : Type*} [Group G] (x z : G) {p a : ℕ}
    (hx : x ^ p = z ^ a) (n : ℕ) : x ^ n = x ^ (n % p) * z ^ (a * (n / p)) := by
  calc
    x ^ n = x ^ (n % p + p * (n / p)) := by rw [Nat.mod_add_div]
    _ = x ^ (n % p) * z ^ (a * (n / p)) := by rw [pow_add, pow_mul, hx, pow_mul]

private theorem PrimeCubeChart.word_product {p : ℕ} (hp : 0 < p) {a b c : Fin p}
    {G : Type*} [Group G] (S : PrimeCubeChart p a b c G) (u v : Fin p × Fin p × Fin p) :
    primeCubeWord S.x S.y S.z u * primeCubeWord S.x S.y S.z v =
      primeCubeWord S.x S.y S.z (primeCubeProduct hp a b c u v) := by
  let x := S.x
  let y := S.y
  let z := S.z
  rw [primeCubeWord, primeCubeWord, prime_cube_word_product_raw x y z c S.central S.exchange]
  let i := (u.1 : ℕ) + v.1
  let j := (u.2.1 : ℕ) + v.2.1
  let m := (c : ℕ) * ((u.2.1 : ℕ) * v.1) + ((u.2.2 : ℕ) + v.2.2)
  let k := (a : ℕ) * (i / p) + (b : ℕ) * (j / p) + m
  change x ^ i * y ^ j * z ^ m = x ^ (i % p) * y ^ (j % p) * z ^ (k % p)
  have hzmod : z ^ k = z ^ (k % p) := by
    simpa only [pow_zero, Nat.zero_mul, mul_one] using pow_reduce_by_kernel_power z z (a := 0)
      (by simpa only [pow_zero] using S.kernelPower) k
  calc
    x ^ i * y ^ j * z ^ m =
        (x ^ (i % p) * z ^ ((a : ℕ) * (i / p))) * (y ^ (j % p) * z ^ ((b : ℕ) * (j / p))) * z ^ m := by
          rw [pow_reduce_by_kernel_power x z S.firstPower i, pow_reduce_by_kernel_power y z S.secondPower j]
    _ = x ^ (i % p) * y ^ (j % p) * (z ^ ((a : ℕ) * (i / p)) * z ^ ((b : ℕ) * (j / p))) * z ^ m := by
      rw [((S.central (y ^ (j % p))).pow_left ((a : ℕ) * (i / p))).mul_mul_mul_comm]
    _ = x ^ (i % p) * y ^ (j % p) * z ^ (k % p) := by
      rw [← hzmod]
      simp only [k, pow_add, mul_assoc]

/-- Two charts with the same three residues describe isomorphic groups. -/
theorem PrimeCubeChart.mulEquiv {p : ℕ} (hp : 0 < p) {a b c : Fin p}
    {G H : Type*} [Group G] [Group H] (S : PrimeCubeChart p a b c G)
    (T : PrimeCubeChart p a b c H) : Nonempty (G ≃* H) := by
  let e := Equiv.ofBijective _ S.bijective
  let e' := Equiv.ofBijective _ T.bijective
  let f := e.symm.trans e'
  have hf (u : Fin p × Fin p × Fin p) :
      f (primeCubeWord S.x S.y S.z u) = primeCubeWord T.x T.y T.z u := by
    change e' (e.symm (e u)) = e' u
    rw [e.symm_apply_apply]
  refine ⟨{ f with map_mul' := ?_ }⟩
  intro g h
  obtain ⟨u, rfl⟩ := S.bijective.2 g
  obtain ⟨v, rfl⟩ := S.bijective.2 h
  change f (primeCubeWord S.x S.y S.z u * primeCubeWord S.x S.y S.z v) =
    f (primeCubeWord S.x S.y S.z u) * f (primeCubeWord S.x S.y S.z v)
  rw [S.word_product hp u v, hf, hf, hf, T.word_product hp u v]

end Erdos1160

/-- info: 'Erdos1160.PrimeCubeChart.mulEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.PrimeCubeChart.mulEquiv
