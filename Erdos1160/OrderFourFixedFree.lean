module

public import Erdos1160.OrderFourAndSix

/-!
# Fixed-point-free automorphisms at order four

The cyclic group has a unique involution, so a fixed-point-free
automorphism at order four forces the Klein four model.
-/

@[expose] public section

namespace Erdos1160

/-- A group of order four carrying a fixed-point-free automorphism is Klein four. -/
theorem nonempty_klein_four_of_fixed_free_mulAut {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 4) (a : MulAut G) (ha : ∀ x : G, a x = x → x = 1) :
    Nonempty (G ≃* Multiplicative (ZMod 2 × ZMod 2)) := by
  rcases order_four_models G hG with h | h
  · obtain ⟨e⟩ := h
    let x := Multiplicative.ofAdd (2 : ZMod 4)
    let b : MulAut (Multiplicative (ZMod 4)) := MulAut.congr e a
    have hx : x ≠ 1 := by decide +kernel
    have hs : b x ^ 2 = 1 := by
      rw [← map_pow, show x ^ 2 = 1 by decide +kernel, map_one]
    have hn : b x ≠ 1 := fun he => hx (b.injective (he.trans (map_one b).symm))
    have hu : ∀ y : ZMod 4, y + y = 0 → y ≠ 0 → y = 2 := by decide +kernel
    have he : b x = x := by
      apply Multiplicative.toAdd.injective
      apply hu
      · simpa only [pow_two, toAdd_mul, toAdd_one] using
          congrArg Multiplicative.toAdd hs
      · exact fun hz => hn (Multiplicative.toAdd.injective hz)
    have hf : a (e.symm x) = e.symm x := e.injective
      (he.trans (e.apply_symm_apply x).symm)
    exact (hx (by rw [← e.apply_symm_apply x, ha _ hf, map_one])).elim
  · exact h

/-- Every element squares to one under the same order-four hypotheses. -/
theorem sq_eq_one_of_card_four_of_fixed_free_mulAut {G : Type} [Group G] [Finite G]
    (hG : Nat.card G = 4) (a : MulAut G) (ha : ∀ x : G, a x = x → x = 1) (x : G) : x ^ 2 = 1 := by
  obtain ⟨e⟩ := nonempty_klein_four_of_fixed_free_mulAut hG a ha
  apply e.injective
  rw [map_pow, map_one, pow_two]
  apply Multiplicative.toAdd.injective
  exact (by decide +kernel : ∀ y : ZMod 2 × ZMod 2, y + y = 0) (e x).toAdd

end Erdos1160

/-- info: 'Erdos1160.sq_eq_one_of_card_four_of_fixed_free_mulAut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Erdos1160.sq_eq_one_of_card_four_of_fixed_free_mulAut
