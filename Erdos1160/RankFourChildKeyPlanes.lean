module

public import Erdos1160.RankFourChildKeySemantics

/-!
# Checking all assignments of a parent by bitwise operations
-/

@[expose] public section

namespace Erdos1160.RankFourChildKeys

private theorem parity_congr (w x y : ℕ) (h : ∀ i < w, x.testBit i = y.testBit i) :
    BinaryEchelon.bitParity w x = BinaryEchelon.bitParity w y := by
  induction w generalizing x y with
  | zero => rfl
  | succ w ih =>
    rw [BinaryEchelon.bitParity, BinaryEchelon.bitParity, h 0 (by omega),
      ih (x >>> 1) (y >>> 1) (fun i hi => by simpa only [Nat.testBit_shiftRight] using h (1+i) (by omega))]

private theorem parity_extend (w x : ℕ) :
    BinaryEchelon.bitParity (w+1) x = (BinaryEchelon.bitParity w x ^^ x.testBit w) := by
  induction w generalizing x with
  | zero => simp [BinaryEchelon.bitParity]
  | succ w ih =>
    rw [BinaryEchelon.bitParity, ih (x >>> 1), BinaryEchelon.bitParity, Nat.testBit_shiftRight, Nat.add_comm 1 w]
    cases x.testBit 0 <;> cases BinaryEchelon.bitParity w (x >>> 1) <;> cases x.testBit (w+1) <;> rfl

/-- A bit at a is the parity of the dot product of a and mask in w binary coordinates. -/
def parityPlane : ℕ → ℕ → ℕ
  | 0, _ => 0
  | w+1, mask =>
    let half := 2^w
    let lo := parityPlane w mask
    let hi := if mask.testBit w then (2^half-1) ^^^ lo else lo
    (lo % 2^half) ||| (hi <<< half)

theorem parityPlane_bit (w mask a : ℕ) (ha : a < 2^w) :
    (parityPlane w mask).testBit a = BinaryEchelon.bitParity w (a &&& mask) := by
  induction w generalizing a with
  | zero => simp [parityPlane, BinaryEchelon.bitParity]
  | succ w ih =>
    rw [parityPlane, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, parity_extend]
    by_cases hlo : a < 2^w
    · have hbit := Nat.testBit_lt_two_pow (x := a) (i := w) hlo
      simp [hlo, Nat.not_le.mpr hlo, Nat.testBit_and, hbit, ih a hlo]
    · let b := a-2^w
      have hle : 2^w ≤ a := by omega
      have hab : a = 2^w+b := by dsimp [b]; omega
      have hb : b < 2^w := by rw [pow_succ] at ha; dsimp [b]; omega
      have hlow : BinaryEchelon.bitParity w (a &&& mask) = BinaryEchelon.bitParity w (b &&& mask) := by
        apply parity_congr
        intro i hi
        rw [hab, Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow_add_gt hi]
      have hbit : a.testBit w = true := by
        rw [hab, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hb]
        rfl
      simp only [decide_eq_false hlo, decide_eq_true hle, Bool.false_and, Bool.true_and, Bool.false_or,
        Nat.testBit_and, hbit, hlow]
      change (if mask.testBit w then (2^(2^w)-1) ^^^ parityPlane w mask else parityPlane w mask).testBit b = _
      cases hmask : mask.testBit w <;> simp [Nat.testBit_two_pow_sub_one, hb, ih b hb]

/-- Assignment bits failing a single obstruction for a fixed one of the 32 keys. -/
def rowPlane (w r k : ℕ) : ℕ :=
  (if k.testBit 0 then parityPlane w (r >>> (0*w)) else 0) ^^^
  (if k.testBit 1 then parityPlane w (r >>> (1*w)) else 0) ^^^
  (if k.testBit 2 then parityPlane w (r >>> (2*w)) else 0) ^^^
  (if k.testBit 3 then parityPlane w (r >>> (3*w)) else 0) ^^^
  (if k.testBit 4 then parityPlane w (r >>> (4*w)) else 0)

private theorem masks_testBit (u v w x y : Bool) (k : Fin 32) :
    (((if u then 2863311530 else 0) ^^^ (if v then 3435973836 else 0) ^^^
      (if w then 4042322160 else 0) ^^^ (if x then 4278255360 else 0) ^^^
      (if y then 4294901760 else 0) : ℕ).testBit k.val) =
      (((((k.val.testBit 0 && u) ^^ (k.val.testBit 1 && v)) ^^ (k.val.testBit 2 && w)) ^^
        (k.val.testBit 3 && x)) ^^ (k.val.testBit 4 && y)) := by
  revert u v w x y k
  decide +kernel

private theorem testBit_ite_zero (b : Bool) (x i : ℕ) :
    (if b then x else 0).testBit i = (b && x.testBit i) := by cases b <;> simp

theorem rowPlane_bit (w r a : ℕ) (ha : a < 2^w) (k : Fin 32) :
    (rowPlane w r k.val).testBit a = (failedMask w r a).testBit k.val := by
  rw [failedMask, masks_testBit _ _ _ _ _ k]
  simp only [rowPlane, Nat.testBit_xor, testBit_ite_zero, parityPlane_bit w _ a ha, rowBit]

/-- Bits of all assignments surviving the specified key across every obstruction. -/
def keyPlane (w : ℕ) (rows : List ℕ) (k : ℕ) : ℕ :=
  (2^(2^w)-1) ^^^ rows.foldl (fun f r => f ||| rowPlane w r k) 0

theorem keyPlane_bit (w : ℕ) (rows : List ℕ) (a : ℕ) (ha : a < 2^w) (k : Fin 32) :
    (keyPlane w rows k.val).testBit a = (feasibleMask w rows a).testBit k.val := by
  have hfold (rs : List ℕ) (x y : ℕ) (h : x.testBit a = y.testBit k.val) :
      (rs.foldl (fun f r => f ||| rowPlane w r k.val) x).testBit a =
        (rs.foldl (fun f r => f ||| failedMask w r a) y).testBit k.val := by
    induction rs generalizing x y with
    | nil => exact h
    | cons r rs ih =>
      apply ih
      rw [Nat.testBit_or, Nat.testBit_or, h, rowPlane_bit w r a ha k]
  have hall : (4294967295 : ℕ).testBit k.val = true :=
    (Nat.testBit_two_pow_sub_one 32 k.val).trans (decide_eq_true k.isLt)
  simp only [keyPlane, feasibleMask, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    decide_eq_true ha, hall, hfold rows 0 0 (by simp)]


def planeCount (planes : Array ℕ) (a : ℕ) : ℕ :=
  (List.range 32).countP fun k => (planes[k]!).testBit a

def planeWeight (w : ℕ) (planes : Array ℕ) (a : ℕ) : ℕ :=
  2^(3*(w+(planeCount planes a).log2-1)+12)

def planeTotal (w : ℕ) (planes : Array ℕ) : ℕ :=
  (List.range' 1 (2^w-1)).foldl (fun t a => t + planeWeight w planes a) 0

private theorem sum_fold_congr (f g : ℕ → ℕ) (l : List ℕ) (t : ℕ) (h : ∀ a ∈ l, f a = g a) :
    l.foldl (fun acc a => acc + f a) t = l.foldl (fun acc a => acc + g a) t := by
  induction l generalizing t with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons, h a (by simp)]
    exact ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem totalWeight_eq_planeTotal (w : ℕ) (rows : List ℕ) (planes : Array ℕ)
    (h : ∀ k : Fin 32, planes[k.val]! = keyPlane w rows k.val) :
    totalWeight w rows = planeTotal w planes := by
  have he (a : ℕ) (ha : a < 2^w) : feasibleKeyCount w rows a = planeCount planes a := by
    apply List.countP_congr
    intro k hk
    let k' : Fin 32 := ⟨k, List.mem_range.mp hk⟩
    rw [show planes[k]! = keyPlane w rows k from h k', keyPlane_bit w rows a ha k']
  apply sum_fold_congr (weight w rows) (planeWeight w planes) _ 0
  intro a ha
  have hl := List.mem_range'_1.mp ha
  have hp := Nat.two_pow_pos w
  simp only [weight, dimension, planeWeight, he a (by omega)]

end Erdos1160.RankFourChildKeys
