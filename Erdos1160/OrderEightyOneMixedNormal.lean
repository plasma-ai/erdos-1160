module

public import Erdos1160.OrderEightyOneAbelianLifts
import all Erdos1160.OrderEightyOneAbelianChart

/-!
# Three mixed class-two charts at order 81

When the ninth power of the first lift is nontrivial, multiplying the
second lift by a suitable cube of the first makes its cube trivial.
Otherwise scaling the first lift normalizes any nontrivial cube of the
second lift.
-/

@[expose] public section

namespace Erdos1160

private abbrev Coordinate := Coordinates 9 3 1

private def oneCoordinate : Coordinate := (0, 0, 0, 0)
private def xCoordinate : Coordinate := (1, 0, 0, 0)
private def yCoordinate : Coordinate := (0, 1, 0, 0)

private def coordinatePower (mul : Coordinate → Coordinate → Coordinate)
    (u : Coordinate) : ℕ → Coordinate
  | 0 => oneCoordinate
  | n + 1 => mul (coordinatePower mul u n) u

private def mixedProduct (a b : Fin 3) : Coordinate → Coordinate → Coordinate :=
  product a b 0 1 0 0

private def newFirst (a b : Fin 3) : Coordinate :=
  if a = 0 ∧ b ≠ 0 then coordinatePower (mixedProduct a b) xCoordinate b else xCoordinate

private def newSecond (a b : Fin 3) : Coordinate :=
  if a = 0 then yCoordinate
  else
    let mul := mixedProduct a b
    let pow := coordinatePower mul
    pow (mul yCoordinate (pow xCoordinate (3 * ((-a * b : Fin 3) : ℕ)))) a

private def centerExponent (a b : Fin 3) : Fin 3 :=
  if a ≠ 0 then a else if b ≠ 0 then b else 1

private def newCenter (a b : Fin 3) : Coordinate := (0, 0, 0, centerExponent a b)

private def firstPower (a : Fin 3) : Fin 3 := if a = 0 then 0 else 1

private def secondPower (a b : Fin 3) : Fin 3 := if a = 0 ∧ b ≠ 0 then 1 else 0

private def normalizedWord (a b : Fin 3) (u : Coordinate) : Coordinate :=
  let mul := mixedProduct a b
  let pow := coordinatePower mul
  mul (mul (pow (newFirst a b) u.1) (pow (newSecond a b) u.2.1))
    (pow (newCenter a b) u.2.2.2)

private def normalizedPreimage (a b : Fin 3) (u : Coordinate) : Coordinate :=
  let (i, j, k, l) := u
  let (i', j') :=
    if a ≠ 0 then
      let r : Fin 3 := -a * b
      let j' := a * j
      (i - Fin.ofNat 9 (3 * r.val * a.val * j'.val), j')
    else if b = 2 then (5 * i, j)
    else (i, j)
  let v := normalizedWord a b (i', j', k, 0)
  (i', j', k, centerExponent a b * (l - v.2.2.2))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem normalized_relations : ∀ a b : Fin 3,
    let mul := mixedProduct a b
    let pow := coordinatePower mul
    centerExponent a b ≠ 0 ∧
      pow (newFirst a b) 9 = pow (newCenter a b) (firstPower a) ∧
      pow (newSecond a b) 3 = pow (newCenter a b) (secondPower a b) ∧
      mul (newSecond a b) (newFirst a b) =
        mul (mul (newCenter a b) (newFirst a b)) (newSecond a b) := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem normalized_right_inverse : ∀ (a b : Fin 3) (u : Coordinate),
    normalizedWord a b (normalizedPreimage a b u) = u := by
  decide +kernel

/-- A mixed chart with a nonzero swap has one of three normalized power patterns. -/
theorem order81_mixed_chart_normalize {G : Type*} [Group G] {a b : Fin 3}
    (h : Order81CentralChart G 9 3 1 a b 0 1 0 0) :
    Order81CentralChart G 9 3 1 0 0 0 1 0 0 ∨
      Order81CentralChart G 9 3 1 1 0 0 1 0 0 ∨
      Order81CentralChart G 9 3 1 0 1 0 1 0 0 := by
  obtain ⟨x, y, w, z, hz, hord, hx, hy, hw, hyx, hwx, hwy, hbij⟩ := h
  let W : Coordinate → G := word x y w z
  let mul := mixedProduct a b
  change Function.Bijective W at hbij
  let : Finite G := Finite.of_surjective W hbij.surjective
  have hz3 : z ^ 3 = 1 := hord ▸ pow_orderOf_eq_one z
  have hmul (u v : Coordinate) : W u * W v = W (mul u v) :=
    word_product a b 0 1 0 0 x y w z hz hz3 hx hy hw hyx hwx hwy u v
  have hone : W oneCoordinate = 1 := by simp [W, word, oneCoordinate]
  have hpow (u : Coordinate) (n : ℕ) : W u ^ n = W (coordinatePower mul u n) := by
    induction n with
    | zero => simp only [pow_zero, coordinatePower, hone]
    | succ n ih => rw [pow_succ, ih, hmul, coordinatePower]
  have hz' : W (newCenter a b) = z ^ (centerExponent a b : ℕ) := by
    simp [W, word, newCenter]
  obtain ⟨hc, hx', hy', hyx'⟩ := normalized_relations a b
  have hord' : orderOf (W (newCenter a b)) = 3 := by
    rw [hz', orderOf_pow, hord]
    exact (show ∀ i : Fin 3, i ≠ 0 → 3 / Nat.gcd 3 (i : ℕ) = 3 by decide +kernel) _ hc
  have hxW : W (newFirst a b) ^ 9 = W (newCenter a b) ^ (firstPower a : ℕ) := by
    rw [hpow, hpow]
    exact congrArg W hx'
  have hyW : W (newSecond a b) ^ 3 = W (newCenter a b) ^ (secondPower a b : ℕ) := by
    rw [hpow, hpow]
    exact congrArg W hy'
  have hyxW : W (newSecond a b) * W (newFirst a b) =
      W (newCenter a b) ^ ((1 : Fin 3) : ℕ) * W (newFirst a b) * W (newSecond a b) := by
    rw [Fin.val_one, pow_one, hmul, hmul, hmul]
    exact congrArg W hyx'
  let W' : Coordinate → G := word (W (newFirst a b)) (W (newSecond a b)) 1 (W (newCenter a b))
  have hword (u : Coordinate) : W' u = W (normalizedWord a b u) := by
    change W (newFirst a b) ^ (u.1 : ℕ) * W (newSecond a b) ^ (u.2.1 : ℕ) *
        1 ^ (u.2.2.1 : ℕ) * W (newCenter a b) ^ (u.2.2.2 : ℕ) =
      W (mul (mul (coordinatePower mul (newFirst a b) u.1)
        (coordinatePower mul (newSecond a b) u.2.1))
        (coordinatePower mul (newCenter a b) u.2.2.2))
    rw [one_pow, mul_one, ← hmul, ← hmul, ← hpow, ← hpow, ← hpow]
  have hsurj : Function.Surjective W' := by
    intro t
    obtain ⟨u, rfl⟩ := hbij.surjective t
    refine ⟨normalizedPreimage a b u, ?_⟩
    rw [hword, normalized_right_inverse]
  have hbij' : Function.Bijective W' :=
    ⟨(Finite.injective_iff_surjective_of_equiv (Equiv.ofBijective W hbij)).mpr hsurj, hsurj⟩
  have hzW (t : G) : Commute (W (newCenter a b)) t := by
    rw [hz']
    exact (hz t).pow_left _
  have hnew : Order81CentralChart G 9 3 1 (firstPower a) (secondPower a b) 0 1 0 0 :=
    ⟨W (newFirst a b), W (newSecond a b), 1, W (newCenter a b), hzW, hord',
      hxW, hyW, by simp, hyxW, by simp, by simp, hbij'⟩
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · exact Or.inl (by simpa [firstPower, secondPower, ha, hb] using hnew)
    · exact Or.inr (Or.inr (by simpa [firstPower, secondPower, ha, hb] using hnew))
  · exact Or.inr (Or.inl (by simpa [firstPower, secondPower, ha] using hnew))

end Erdos1160

/-- info: 'Erdos1160.order81_mixed_chart_normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.order81_mixed_chart_normalize
