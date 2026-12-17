module

public import Erdos1160.Order24864BlockMover

/-! # Fixed points of the product with the marked involution -/

@[expose] public section

open Equiv

namespace Erdos1160.Order24864

theorem matching_shape (s : Perm BlockPoints) (u : Perm (Fin 54)) (w : Fin 54 → Bool)
    (hu : u ^ 2 = 1) (hfree : ∀ x, s x ≠ x)
    (hb : ∀ i b, s (.inr (i,b)) = .inr (u i, b ^^ w i))
    (hw : ∀ i, u i = i → w i = true)
    (hfix : Nat.card (Function.fixedPoints (fun x => s (flip x))) = 0 ∨
      Nat.card (Function.fixedPoints (fun x => s (flip x))) = 4) :
    u.cycleType = Multiset.replicate 27 2 ∨ u.cycleType = Multiset.replicate 26 2 := by
  classical
  let U := Function.fixedPoints u
  let T := Function.fixedPoints (fun x => s (flip x))
  have hiff (i : Fin 54) (b : Bool) :
      s (flip (.inr (i,b))) = .inr (i,b) ↔ u i = i := by
    change s (.inr (i,!b)) = .inr (i,b) ↔ u i = i
    rw [hb, Sum.inr.injEq, Prod.mk.injEq]
    refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
    rw [hw i h]
    cases b <;> rfl
  let f (t : U × Bool) : T := ⟨.inr (t.1.val,t.2), (hiff _ _).mpr t.1.property⟩
  have hi : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have hcd : (a.val,b) = (c.val,d) := Sum.inr.inj (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst hcd)) (show b = d from congrArg Prod.snd hcd)
  have hsur : Function.Surjective f := by
    rintro ⟨x,hx⟩
    rcases x with a | ⟨i,b⟩
    · exact (hfree (.inl a) hx).elim
    · exact ⟨(⟨i,(hiff i b).mp hx⟩,b),rfl⟩
  have hc := Nat.card_congr (Equiv.ofBijective f ⟨hi,hsur⟩)
  rw [Nat.card_prod, show Nat.card Bool = 2 by simp] at hc
  have hcnt : Nat.card U = 0 ∨ Nat.card U = 2 := by
    change _ = Nat.card T at hc
    change Nat.card T = 0 ∨ Nat.card T = 4 at hfix
    omega
  have ht := Perm.cycleType_of_pow_prime_eq_one hu
  have hsize : Nat.card U = 54 - u.cycleType.card * 2 := by
    change Nat.card (Function.fixedPoints u) = _
    rw [Nat.card_eq_fintype_card, Perm.card_fixedPoints, Fintype.card_fin]
    nth_rw 1 [ht]
    rw [Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id]
  have hle := u.sum_cycleType_le
  rw [Fintype.card_fin, ht, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hle
  rcases hcnt with h | h
  · exact Or.inl ((show u.cycleType.card = 27 by omega) ▸ ht)
  · exact Or.inr ((show u.cycleType.card = 26 by omega) ▸ ht)

end Erdos1160.Order24864
