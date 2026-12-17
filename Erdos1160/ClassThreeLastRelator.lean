module

public import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.Group

/-!
# A forced relator in a central class-three quotient extension
-/

@[expose] public section

namespace Erdos1160

/-- If the last three relators take central values, the last relator vanishes. -/
theorem classThreeLastRelator {G : Type*} [Group G] (x y z w : G)
    (hyx : y * x = x * y * z) (hzx : z * x = x * z * w)
    (hzy : (z * y) * (y * z)⁻¹ ∈ Subgroup.center G)
    (hwx : (w * x) * (x * w)⁻¹ ∈ Subgroup.center G)
    (hwy : (w * y) * (y * w)⁻¹ ∈ Subgroup.center G) : w * y = y * w := by
  let a := (w * x) * (x * w)⁻¹
  let b := (w * y) * (y * w)⁻¹
  let c := (z * y) * (y * z)⁻¹
  have ha (t : G) : t * a = a * t := Subgroup.mem_center_iff.mp hwx t
  have hb (t : G) : t * b = b * t := Subgroup.mem_center_iff.mp hwy t
  have hc (t : G) : t * c = c * t := Subgroup.mem_center_iff.mp hzy t
  have shift (g t : G) : MulAut.conj g t = ((g * t) * (t * g)⁻¹) * t := by
    rw [MulAut.conj_apply]
    group
  have hxy : (a * x) * (b * y) = (a * b) * (x * y) := by
    calc
      _ = a * (x * b) * y := by group
      _ = a * (b * x) * y := by rw [hb x]
      _ = _ := by group
  have hyx' : (b * y) * (a * x) = (a * b) * (y * x) := by
    rw [← mul_assoc, mul_assoc b y a, ha y, ← mul_assoc b a y, ha b]
    simp only [mul_assoc]
  have hz : MulAut.conj w z = z := by
    have h := congrArg (MulAut.conj w) hyx
    simp only [map_mul] at h
    rw [shift w x, shift w y] at h
    change (b * y) * (a * x) = (a * x) * (b * y) * MulAut.conj w z at h
    rw [hyx', hxy, hyx, ← mul_assoc] at h
    exact (mul_left_cancel h).symm
  have hwz : w * z = z * w := by
    exact mul_inv_eq_iff_eq_mul.mp (show w * z * w⁻¹ = z from hz)
  have hzx' : MulAut.conj z x = x * w := by
    rw [MulAut.conj_apply, hzx, mul_assoc x z w, ← hwz]
    group
  have hzz : MulAut.conj z z = z := by rw [MulAut.conj_apply]; group
  have h := congrArg (MulAut.conj z) hyx
  simp only [map_mul] at h
  rw [hzx', hzz, shift z y] at h
  change (c * y) * (x * w) = (x * w) * (c * y) * z at h
  have h' : (y * x) * w = ((x * w) * y) * z := by
    apply mul_left_cancel (a := c)
    calc
      c * (y * x * w) = (c * y) * (x * w) := by group
      _ = (x * w) * (c * y) * z := h
      _ = c * (x * w * y * z) := by rw [← mul_assoc (x * w) c y, hc (x * w)]; group
  rw [hyx, mul_assoc (x * y) z w, ← hwz, ← mul_assoc (x * y) w z] at h'
  exact (mul_left_cancel (a := x) (by simpa only [mul_assoc] using (mul_right_cancel h').symm))

end Erdos1160
