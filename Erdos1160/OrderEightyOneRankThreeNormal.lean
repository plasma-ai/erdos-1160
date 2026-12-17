module

public import Erdos1160.OrderEightyOneAbelianLifts
import all Erdos1160.OrderEightyOneAbelianChart

/-!
# Normalized noncommuting charts of order eighty-one

The commutator pairing on the elementary abelian quotient has a one-dimensional
radical. Changing the third lift puts it in the radical, after which the cube
map is zero, nonzero with the radical in its kernel, or nonzero on the radical.
-/

@[expose] public section

namespace Erdos1160

private abbrev Coordinate := Coordinates 3 3 3

private def oneCoordinate : Coordinate := (0, 0, 0, 0)
private def xCoordinate : Coordinate := (1, 0, 0, 0)
private def yCoordinate : Coordinate := (0, 1, 0, 0)
private def wCoordinate : Coordinate := (0, 0, 1, 0)
private def zCoordinate : Coordinate := (0, 0, 0, 1)

private def coordinatePower (mul : Coordinate → Coordinate → Coordinate)
    (u : Coordinate) : ℕ → Coordinate
  | 0 => oneCoordinate
  | n + 1 => mul (coordinatePower mul u n) u

private structure NormalizedChart where
  x : Coordinate
  y : Coordinate
  w : Coordinate
  z : Fin 3
  mode : Fin 3

private def NormalizedChart.zCoordinate (chart : NormalizedChart) : Coordinate := (0, 0, 0, chart.z)

private def NormalizedChart.xCube (chart : NormalizedChart) : Fin 3 :=
  if chart.mode = 1 then 1 else 0

private def NormalizedChart.wCube (chart : NormalizedChart) : Fin 3 :=
  if chart.mode = 2 then 1 else 0

private def radicalCoordinate (mul : Coordinate → Coordinate → Coordinate) (e f : Fin 3) :
    Coordinate :=
  let pow := coordinatePower mul
  mul (mul wCoordinate (pow xCoordinate f)) (pow yCoordinate (-e : Fin 3))

private def normalizedChart (a b c e f : Fin 3) : NormalizedChart :=
  let mul : Coordinate → Coordinate → Coordinate := product a b c 1 e f
  let pow := coordinatePower mul
  let x := xCoordinate
  let y := yCoordinate
  let w := radicalCoordinate mul e f
  let wCube := (pow w 3).2.2.2
  if wCube ≠ 0 then
    let t := pow w wCube
    ⟨mul x (pow t (-a : Fin 3)), mul y (pow t (-b : Fin 3)), t, 1, 2⟩
  else if a ≠ 0 then
    let y' := pow y a
    ⟨x, mul y' (pow x (-b : Fin 3)), w, a, 1⟩
  else if b ≠ 0 then
    ⟨y, pow x (-b : Fin 3), w, b, 1⟩
  else
    ⟨x, y, w, 1, 0⟩

private def normalizedWord (mul : Coordinate → Coordinate → Coordinate)
    (chart : NormalizedChart) (u : Coordinate) : Coordinate :=
  let pow := coordinatePower mul
  mul (mul (mul (pow chart.x u.1) (pow chart.y u.2.1)) (pow chart.w u.2.2.1))
    (pow chart.zCoordinate u.2.2.2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem normalizedChart_relations : ∀ a b c e f : Fin 3,
    let mul : Coordinate → Coordinate → Coordinate := product a b c 1 e f
    let pow := coordinatePower mul
    let chart := normalizedChart a b c e f
    chart.z ≠ 0 ∧
      pow chart.x 3 = pow chart.zCoordinate chart.xCube ∧
      pow chart.y 3 = oneCoordinate ∧
      pow chart.w 3 = pow chart.zCoordinate chart.wCube ∧
      mul chart.y chart.x = mul (mul chart.zCoordinate chart.x) chart.y ∧
      mul chart.w chart.x = mul chart.x chart.w ∧
      mul chart.w chart.y = mul chart.y chart.w := by
  decide +kernel

/-- Invert the change of quotient coordinates, then correct the central coordinate. -/
private def normalizedPreimage (a b c e f : Fin 3) (u : Coordinate) : Coordinate :=
  let mul : Coordinate → Coordinate → Coordinate := product a b c 1 e f
  let chart := normalizedChart a b c e f
  let wCube := (coordinatePower mul (radicalCoordinate mul e f) 3).2.2.2
  let (i, j, k, l) := u
  let i' := i - f * k
  let j' := j + e * k
  let (r, s, t) :=
    if wCube ≠ 0 then (i', j', wCube * k + a * i' + b * j')
    else if a ≠ 0 then (i' + b * (a * j'), a * j', k)
    else if b ≠ 0 then (j', -b * i', k)
    else (i', j', k)
  let v := normalizedWord mul chart (r, s, t, 0)
  (r, s, t, chart.z * (l - v.2.2.2))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem normalizedPreimage_lifts : ∀ a b c e f : Fin 3,
    let W := normalizedWord (product a b c 1 e f) (normalizedChart a b c e f)
    let preimage := normalizedPreimage a b c e f
    W (preimage xCoordinate) = xCoordinate ∧ W (preimage yCoordinate) = yCoordinate ∧
      W (preimage wCoordinate) = wCoordinate ∧ W (preimage zCoordinate) = zCoordinate := by
  decide +kernel

/-- An elementary quotient chart with commuting coordinate lifts is abelian. -/
theorem order81_chart_commutative {G : Type*} [Group G] {m n p : ℕ} {a b c : Fin 3}
    (h : Order81CentralChart G m n p a b c 0 0 0) : IsMulCommutative G := by
  obtain ⟨x, y, w, z, hz, ho, hx, hy, hw, hyx, hwx, hwy, hbij⟩ := h
  apply isMulCommutative_iff.mpr
  have hz3 : z ^ 3 = 1 := ho ▸ pow_orderOf_eq_one z
  intro g h
  obtain ⟨u, rfl⟩ := hbij.surjective g
  obtain ⟨v, rfl⟩ := hbij.surjective h
  change word x y w z u * word x y w z v = word x y w z v * word x y w z u
  rw [word_product a b c 0 0 0 x y w z hz hz3 hx hy hw hyx hwx hwy,
    word_product a b c 0 0 0 x y w z hz hz3 hx hy hw hyx hwx hwy]
  congr 1
  simp [product, carries, cross, Nat.add_comm]

/-- Every noncommuting chart with elementary quotient has one of three normalized cube patterns. -/
theorem order81_rank_three_chart_normalize {G : Type*} [Group G] {a b c e f : Fin 3}
    (h : Order81CentralChart G 3 3 3 a b c 1 e f) :
    Order81CentralChart G 3 3 3 0 0 0 1 0 0 ∨
      Order81CentralChart G 3 3 3 1 0 0 1 0 0 ∨
      Order81CentralChart G 3 3 3 0 0 1 1 0 0 := by
  obtain ⟨x, y, w, z, hz, ho, hx, hy, hw, hyx, hwx, hwy, hbij⟩ := h
  let W : Coordinate → G := word x y w z
  let mul : Coordinate → Coordinate → Coordinate := product a b c 1 e f
  let chart := normalizedChart a b c e f
  change Function.Bijective W at hbij
  let : Finite G := Finite.of_surjective W hbij.surjective
  have hz3 : z ^ 3 = 1 := ho ▸ pow_orderOf_eq_one z
  have hmul (u v : Coordinate) : W u * W v = W (mul u v) :=
    word_product a b c 1 e f x y w z hz hz3 hx hy hw hyx hwx hwy u v
  have hone : W oneCoordinate = 1 := by simp [W, word, oneCoordinate]
  have hpow (u : Coordinate) (n : ℕ) : W u ^ n = W (coordinatePower mul u n) := by
    induction n with
    | zero => simp only [pow_zero, coordinatePower, hone]
    | succ n ih =>
      rw [pow_succ, ih, hmul, coordinatePower]
  have hz' : W chart.zCoordinate = z ^ (chart.z : ℕ) := by
    simp [W, word, NormalizedChart.zCoordinate]
  obtain ⟨hn, hx', hy', hw', hyx', hwx', hwy'⟩ := normalizedChart_relations a b c e f
  have ho' : orderOf (W chart.zCoordinate) = 3 := by
    rw [hz', orderOf_pow, ho]
    exact (show ∀ i : Fin 3, i ≠ 0 → 3 / Nat.gcd 3 (i : ℕ) = 3 by decide +kernel) chart.z hn
  have hword (u : Coordinate) : W (normalizedWord mul chart u) =
      W chart.x ^ (u.1 : ℕ) * W chart.y ^ (u.2.1 : ℕ) * W chart.w ^ (u.2.2.1 : ℕ) *
        W chart.zCoordinate ^ (u.2.2.2 : ℕ) := by
    simp only [normalizedWord, ← hmul, ← hpow]
  have hzW (t : G) : Commute (W chart.zCoordinate) t := by
    rw [hz']
    exact (hz t).pow_left _
  have hzW3 : W chart.zCoordinate ^ 3 = 1 := ho' ▸ pow_orderOf_eq_one _
  have hxW : W chart.x ^ 3 = W chart.zCoordinate ^ (chart.xCube : ℕ) := by
    rw [hpow, hpow]
    exact congrArg W hx'
  have hyW : W chart.y ^ 3 = W chart.zCoordinate ^ ((0 : Fin 3) : ℕ) := by
    rw [hpow, Fin.val_zero, pow_zero, ← hone]
    exact congrArg W hy'
  have hwW : W chart.w ^ 3 = W chart.zCoordinate ^ (chart.wCube : ℕ) := by
    rw [hpow, hpow]
    exact congrArg W hw'
  have hyxW : W chart.y * W chart.x = W chart.zCoordinate ^ ((1 : Fin 3) : ℕ) *
      W chart.x * W chart.y := by
    rw [Fin.val_one, pow_one, hmul, hmul, hmul]
    exact congrArg W hyx'
  have hwxW : W chart.w * W chart.x = W chart.zCoordinate ^ ((0 : Fin 3) : ℕ) *
      W chart.x * W chart.w := by
    rw [Fin.val_zero, pow_zero, one_mul, hmul, hmul]
    exact congrArg W hwx'
  have hwyW : W chart.w * W chart.y = W chart.zCoordinate ^ ((0 : Fin 3) : ℕ) *
      W chart.y * W chart.w := by
    rw [Fin.val_zero, pow_zero, one_mul, hmul, hmul]
    exact congrArg W hwy'
  let W' : Coordinate → G := word (W chart.x) (W chart.y) (W chart.w) (W chart.zCoordinate)
  let S : Submonoid G := {
    carrier := Set.range W'
    one_mem' := ⟨oneCoordinate, by simp [W', word, oneCoordinate]⟩
    mul_mem' := by
      rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
      exact ⟨_, (word_product chart.xCube 0 chart.wCube 1 0 0 _ _ _ _ hzW hzW3
        hxW hyW hwW hyxW hwxW hwyW u v).symm⟩
  }
  have hmem (u : Coordinate) (hu :
      normalizedWord mul chart (normalizedPreimage a b c e f u) = u) : W u ∈ S :=
    ⟨normalizedPreimage a b c e f u, (hword _).symm.trans (congrArg W hu)⟩
  obtain ⟨hX, hY, hW, hZ⟩ := normalizedPreimage_lifts a b c e f
  have hxS : x ∈ S := by simpa [W, word, xCoordinate] using hmem xCoordinate hX
  have hyS : y ∈ S := by simpa [W, word, yCoordinate] using hmem yCoordinate hY
  have hwS : w ∈ S := by simpa [W, word, wCoordinate] using hmem wCoordinate hW
  have hzS : z ∈ S := by simpa [W, word, zCoordinate] using hmem zCoordinate hZ
  have hsurj : Function.Surjective W' := by
    intro t
    obtain ⟨u, rfl⟩ := hbij.surjective t
    change W u ∈ S
    exact S.mul_mem (S.mul_mem (S.mul_mem (S.pow_mem hxS _) (S.pow_mem hyS _))
      (S.pow_mem hwS _)) (S.pow_mem hzS _)
  have hbij' : Function.Bijective W' :=
    ⟨(Finite.injective_iff_surjective_of_equiv (Equiv.ofBijective W hbij)).mpr hsurj, hsurj⟩
  have hnew : Order81CentralChart G 3 3 3 chart.xCube 0 chart.wCube 1 0 0 :=
    ⟨W chart.x, W chart.y, W chart.w, W chart.zCoordinate, hzW, ho', hxW, hyW, hwW,
      hyxW, hwxW, hwyW, hbij'⟩
  have hmode : chart.mode = 0 ∨ chart.mode = 1 ∨ chart.mode = 2 :=
    (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide +kernel) chart.mode
  rcases hmode with hmode | hmode | hmode
  · exact Or.inl (by simpa [NormalizedChart.xCube, NormalizedChart.wCube, hmode] using hnew)
  · right
    left
    simpa [NormalizedChart.xCube, NormalizedChart.wCube, hmode] using hnew
  · right
    right
    simpa [NormalizedChart.xCube, NormalizedChart.wCube, hmode] using hnew

/--
info: 'Erdos1160.order81_rank_three_chart_normalize' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms order81_rank_three_chart_normalize

end Erdos1160
