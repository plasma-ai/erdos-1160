module

public import Erdos1160.HigmanWord
public import Erdos1160.HigmanBetaSplit
public import Erdos1160.HigmanBitCollection
import Mathlib.Tactic.Abel

@[expose] public section

set_option autoImplicit false

open Finset

namespace Erdos1160.Higman

variable {G : Type*} [Group G]

/-- The product of ordered lift words is governed by the upper triangular
bilinear form of their squares and pairwise swap coefficients. -/
theorem bitWord_mul_of_coefficients {d k : ℕ}
    (ι : Multiplicative (Fin k → ZMod 2) →* G)
    (hι : ∀ (w : Fin k → ZMod 2) (g : G), Commute (ι (Multiplicative.ofAdd w)) g)
    (a : Fin d → G) (b : Idx d → Fin k → ZMod 2)
    (hdiag : ∀ i, a i ^ 2 = ι (Multiplicative.ofAdd (b ⟨(i, i), le_rfl⟩)))
    (hswap : ∀ p : Idx d, p.1.1 < p.1.2 →
      a p.1.1 * a p.1.2 = a p.1.2 * a p.1.1 * ι (Multiplicative.ofAdd (b p)))
    (v w : Fin d → ZMod 2) :
    bitWord a v * bitWord a w = bitWord a (v + w) * ι (Multiplicative.ofAdd (beta b v w)) := by
  induction d with
  | zero =>
    have hb : beta b v w = 0 := by
      funext j
      simp [beta, Finset.univ_eq_empty]
    simp [bitWord, hb]
  | succ d ih =>
    let A := bitWord (a ∘ Fin.succ) (Fin.tail v)
    let B := bitWord (a ∘ Fin.succ) (Fin.tail w)
    let AB := bitWord (a ∘ Fin.succ) (Fin.tail v + Fin.tail w)
    let x := a 0 ^ (v 0).val
    let y := a 0 ^ (w 0).val
    let xy := a 0 ^ (v 0 + w 0).val
    let C (z : Fin k → ZMod 2) := ι (Multiplicative.ofAdd z)
    let u := (v 0 * w 0) • b (idxZero 0)
    let s := ∑ j : Fin d, (v 0 * w j.succ) • b (idxZero j.succ)
    let t := beta (b ∘ idxSucc) (Fin.tail v) (Fin.tail w)
    have hAB : A * B = AB * C t := by
      apply ih (a ∘ Fin.succ) (b ∘ idxSucc)
      · intro i
        exact hdiag i.succ
      · intro p hp
        exact hswap (idxSucc p) (Fin.succ_lt_succ_iff.mpr hp)
    have hxB : x * B = B * x * C s := by
      rcases zmod_two_cases (v 0) with h | h
      · simp [x, C, s, h]
      · simpa [x, C, s, h, ZMod.val_one_eq_one_mod, B, Fin.tail_def, Function.comp_apply] using
          (mul_bitWord_of_corrections ι hι (a ∘ Fin.succ) (Fin.tail w) (a 0)
            (fun j => b (idxZero j.succ)) (fun j => hswap (idxZero j.succ) (Fin.succ_pos j)))
    have hxy : x * y = xy * C u := bit_pow_mul_bit_pow_map ι (a 0) _ (hdiag 0) (v 0) (w 0)
    have hβ : beta b v w = u + s + t := by
      exact (Fin.cons_self_tail v) ▸ (Fin.cons_self_tail w) ▸
        (beta_cons b (v 0) (w 0) (Fin.tail v) (Fin.tail w))
    have hCadd (u s : Fin k → ZMod 2) : C (u + s) = C u * C s := map_mul ι _ _
    change (A * x) * (B * y) = (AB * xy) * C (beta b v w)
    calc
      _ = A * ((x * B) * y) := by simp only [mul_assoc]
      _ = A * ((B * x * C s) * y) := by rw [hxB]
      _ = (A * B) * (x * y) * C s := by
        simp only [mul_assoc, (hι s y).eq, C]
      _ = (AB * C t) * (xy * C u) * C s := by rw [hAB, hxy]
      _ = AB * (C t * xy) * (C u * C s) := by simp only [mul_assoc]
      _ = AB * xy * C (t + (u + s)) := by
        rw [show C t * xy = xy * C t from (hι t xy).eq, hCadd, hCadd]
        simp only [mul_assoc]
      _ = _ := by rw [hβ, add_comm t (u + s)]

end Erdos1160.Higman
