module

public import Erdos1160.HigmanGroup
public import Mathlib.GroupTheory.Subgroup.Center

@[expose] public section

namespace Erdos1160.Higman

variable {G Q : Type*} [Group G] [Group Q]

/-- The factor obtained by swapping `x` past `y`. -/
def classTwoSwap (x y : G) : G := x * y * (y * x)⁻¹

theorem classTwoSwap_mem_ker (π : G →* Q) (x y : G) (h : Commute (π x) (π y)) :
    classTwoSwap x y ∈ π.ker := by
  rw [MonoidHom.mem_ker, classTwoSwap, map_mul, map_inv, map_mul, map_mul, h.eq,
    mul_inv_cancel]

theorem classTwoSwap_mem_center (π : G →* Q) (hπ : π.ker ≤ Subgroup.center G)
    (x y : G) (h : Commute (π x) (π y)) : classTwoSwap x y ∈ Subgroup.center G :=
  hπ (classTwoSwap_mem_ker π x y h)

theorem classTwoSwap_mul_right (x y : G) : classTwoSwap x y * (y * x) = x * y := by
  rw [classTwoSwap, mul_assoc, inv_mul_cancel, mul_one]

theorem sq_mem_ker_of_sq_eq_one (π : G →* Q) (x : G) (h : π x ^ 2 = 1) :
    x ^ 2 ∈ π.ker := by
  rw [MonoidHom.mem_ker, map_pow, h]

/-- Combining binary powers creates a square precisely when both bits are one. -/
theorem bit_pow_mul_bit_pow (x : G) (a b : ZMod 2) :
    x ^ a.val * x ^ b.val = x ^ (a + b).val * (x ^ 2) ^ (a * b).val := by
  rcases zmod_two_cases a with rfl | rfl <;> rcases zmod_two_cases b with rfl | rfl <;>
    simp [ZMod.val_one_eq_one_mod, CharTwo.add_self_eq_zero, pow_two]

/-- A binary power uses the original swap equation when the bit is one. -/
theorem mul_bit_pow_swap_of_eq (x y c : G) (h : x * y = y * x * c) (a : ZMod 2) :
    x * y ^ a.val = (y ^ a.val * x) * c ^ a.val := by
  rcases zmod_two_cases a with rfl | rfl
  · simp
  · simpa [ZMod.val_one_eq_one_mod] using h

/-- Swapping two binary powers produces the swap factor when both bits are one. -/
theorem bit_pow_swap_of_eq (x y c : G) (h : x * y = y * x * c) (a b : ZMod 2) :
    x ^ a.val * y ^ b.val = (y ^ b.val * x ^ a.val) * c ^ (a * b).val := by
  rcases zmod_two_cases a with rfl | rfl
  · simp
  · simpa [ZMod.val_one_eq_one_mod] using mul_bit_pow_swap_of_eq x y c h b

theorem bit_pow_swap (x y : G) (h : classTwoSwap x y ∈ Subgroup.center G) (a b : ZMod 2) :
    x ^ a.val * y ^ b.val = (y ^ b.val * x ^ a.val) * (classTwoSwap x y) ^ (a * b).val :=
  bit_pow_swap_of_eq x y (classTwoSwap x y)
    ((classTwoSwap_mul_right x y).symm.trans ((Subgroup.mem_center_iff.mp h _).symm)) a b

/-- The power of an embedded coordinate by a bit is the image of its scalar multiple. -/
theorem map_bit_smul {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (ι : Multiplicative W →* G) (w : W) (a : ZMod 2) :
    (ι (Multiplicative.ofAdd w)) ^ a.val = ι (Multiplicative.ofAdd (a • w)) := by
  rcases zmod_two_cases a with rfl | rfl
  · rw [zero_smul]
    change _ ^ (0 : ℕ) = ι 1
    rw [pow_zero, map_one]
  · simp [ZMod.val_one_eq_one_mod]

variable {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

/-- The square carry in embedded additive coordinates. -/
theorem bit_pow_mul_bit_pow_map (ι : Multiplicative W →* G) (x : G) (w : W)
    (h : x ^ 2 = ι (Multiplicative.ofAdd w)) (a b : ZMod 2) :
    x ^ a.val * x ^ b.val = x ^ (a + b).val * ι (Multiplicative.ofAdd ((a * b) • w)) := by
  rw [← map_bit_smul ι w (a * b), ← h]
  exact bit_pow_mul_bit_pow x a b

/-- The swap carry in embedded additive coordinates. -/
theorem bit_pow_swap_map (ι : Multiplicative W →* G) (x y : G) (w : W)
    (h : x * y = y * x * ι (Multiplicative.ofAdd w)) (a b : ZMod 2) :
    x ^ a.val * y ^ b.val = y ^ b.val * x ^ a.val * ι (Multiplicative.ofAdd ((a * b) • w)) := by
  rw [← map_bit_smul ι w (a * b)]
  exact bit_pow_swap_of_eq x y _ h a b

end Erdos1160.Higman

/-- info: 'Erdos1160.Higman.classTwoSwap_mem_ker' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.classTwoSwap_mem_ker

/-- info: 'Erdos1160.Higman.bit_pow_mul_bit_pow_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.bit_pow_mul_bit_pow_map

/-- info: 'Erdos1160.Higman.bit_pow_swap_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.Higman.bit_pow_swap_map
