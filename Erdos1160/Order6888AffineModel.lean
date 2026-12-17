module

public import Erdos1160.Order6888MarkedCount
import Mathlib.GroupTheory.Perm.Fin

@[expose] public section

open Equiv Subgroup

set_option maxHeartbeats 3000000

namespace Erdos1160

def order6888AffinePoint (a b : ℕ) (i : Fin 42) : Fin 42 :=
  if i.val = 41 then 41 else ⟨(a * i.val + b) % 41, by omega⟩

def order6888Translation : Perm (Fin 42) where
  toFun := order6888AffinePoint 1 1
  invFun := order6888AffinePoint 1 40
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def order6888Dilation : Perm (Fin 42) where
  toFun := order6888AffinePoint 3 0
  invFun := order6888AffinePoint 14 0
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem order6888Translation_cycleType : order6888Translation.cycleType = {41} := by
  have he : order6888Translation = Fin.cycleRange (40 : Fin 42) := by
    apply Equiv.ext
    intro i
    rw [Fin.cycleRange_apply]
    exact (by decide +kernel : ∀ j : Fin 42, order6888Translation j =
      if j < 40 then j + 1 else if j = 40 then 0 else j) i
  rw [he]
  exact Fin.cycleType_cycleRange (by decide : (40 : Fin 42) ≠ 0)

theorem order6888Translation_order : orderOf order6888Translation = 41 := by
  rw [← Perm.lcm_cycleType, order6888Translation_cycleType]
  decide

theorem order6888Dilation_order : orderOf order6888Dilation = 8 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  apply orderOf_eq_prime_pow (p := 2) (n := 2)
  · intro he
    have h := congrArg (fun x : Perm (Fin 42) => x 1) he
    exact (by decide : (order6888Dilation ^ 4) 1 ≠ 1) h
  · apply Equiv.ext
    intro i
    exact (by decide +kernel : ∀ j : Fin 42, (order6888Dilation ^ 8) j = j) i

theorem order6888Dilation_mem_normalizer :
    order6888Dilation ∈ normalizer (zpowers order6888Translation : Set (Perm (Fin 42))) := by
  rw [mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
  have he : (MulAut.conj order6888Dilation) order6888Translation = order6888Translation ^ 3 := by
    apply Equiv.ext
    intro i
    exact (by decide +kernel : ∀ j : Fin 42, (order6888Dilation * order6888Translation *
      order6888Dilation⁻¹) j = (order6888Translation ^ 3) j) i
  change zpowers ((MulAut.conj order6888Dilation) order6888Translation) = _
  rw [he]
  apply eq_of_le_of_card_ge (zpowers_le.mpr (pow_mem (mem_zpowers _) 3))
  rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_pow, order6888Translation_order]
  decide

theorem order6888Dilation_square_cycleType :
    (order6888Dilation ^ 2).cycleType = Multiset.replicate 10 4 := by
  let y := order6888Dilation ^ 2
  have hy : orderOf y = 4 := by rw [show y = _ from rfl, orderOf_pow, order6888Dilation_order]; decide
  have hfix : ∀ i : Fin 42, (y ^ 2) i = i → y i = i := by decide +kernel
  have hcard : y.support.card = 40 := by decide +kernel
  have hm {k : ℕ} (hk : k ∈ y.cycleType) : k = 4 := by
    have hd := (Perm.dvd_of_mem_cycleType hk).trans (dvd_of_eq hy)
    have hge := Perm.two_le_of_mem_cycleType hk
    have hopt : k = 2 ∨ k = 4 := (by decide : ∀ k ∈ Nat.divisors 4, 2 ≤ k → k = 2 ∨ k = 4) k
      (Nat.mem_divisors.mpr ⟨hd, by decide⟩) hge
    rcases hopt with rfl | h
    · exfalso
      obtain ⟨c, hc, hs⟩ := Multiset.mem_map.mp hk
      have hc' : c ∈ y.cycleFactorsFinset := hc
      have hcy := (Perm.mem_cycleFactorsFinset_iff.mp hc').1
      obtain ⟨i, hi⟩ := hcy.nonempty_support
      have ho : orderOf c = 2 := hcy.orderOf.trans hs
      have he := Perm.cycle_is_cycleOf hi hc'
      have hpow : c ^ 2 = 1 := ho ▸ pow_orderOf_eq_one c
      have hfp : (y ^ 2) i = i := by
        rw [← Perm.cycleOf_pow_apply_self, ← he, hpow]; rfl
      exact (Perm.mem_support.mp hi) (by rw [he, Perm.cycleOf_apply_self]; exact hfix i hfp)
    · exact h
  have hrep : y.cycleType = Multiset.replicate y.cycleType.card 4 :=
    Multiset.eq_replicate.mpr ⟨rfl, fun _ => hm⟩
  have hsum := y.sum_cycleType
  conv_lhs at hsum => rw [hrep, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id]
  rw [hcard] at hsum
  exact hrep.trans (congrArg (fun k => Multiset.replicate k 4) (by omega))

end Erdos1160
