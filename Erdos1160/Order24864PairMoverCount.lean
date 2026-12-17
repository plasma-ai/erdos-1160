module

public import Erdos1160.Order24864MatchingShape

/-! # Counting normalized involutions that interchange the marked pair -/

@[expose] public section

open Equiv

namespace Erdos1160.Order24864

private theorem code_square {k : ℕ} (c : MatchingCode k) : c.1.val ^ 2 = 1 := by
  apply Perm.pow_prime_eq_one_iff.mpr
  intro j hj
  rw [c.1.property] at hj
  exact (Multiset.mem_replicate.mp hj).2

private noncomputable def codeBit {k : ℕ} (c : MatchingCode k) (i : Fin 54) : Bool :=
  let u := c.1.val
  let e := Finite.equivFinOfCardEq (card_left (code_square c) c.1.property)
  if hl : i < u i then c.2 (e ⟨i,hl⟩)
  else if hr : u i < u (u i) then c.2 (e ⟨u i,hr⟩)
  else true

private noncomputable def blockValue {k : ℕ} (c : MatchingCode k) (a : Fin 54 × Bool) :
    Fin 54 × Bool := (c.1.val a.1, a.2 ^^ codeBit c a.1)

private noncomputable def value (l : Fin 4 → Fin 4) (c : PairMoverCode) : BlockPoints → BlockPoints :=
  Sum.map l (Sum.elim blockValue blockValue c)

def IsPairMover (l : Fin 4 → Fin 4) (s : Perm BlockPoints) : Prop :=
  s ^ 2 = 1 ∧ (∀ x, s x ≠ x) ∧ (∀ x, s (flip x) = flip (s x)) ∧
    (∀ a, s (.inl a) = .inl (l a)) ∧
      (Nat.card (Function.fixedPoints (fun x => s (flip x))) = 0 ∨
        Nat.card (Function.fixedPoints (fun x => s (flip x))) = 4)

/-- Once the action on the four fixed points is specified, all possible
swappers fit in the two oriented block inventories. -/
theorem card_pairMovers (l : Fin 4 → Fin 4) :
    Nat.card {s : Perm BlockPoints // IsPairMover l s} ≤ 307399553889444303077449099743285215232000000 := by
  classical
  let T := {s : Perm BlockPoints // IsPairMover l s}
  have hcode (s : T) : ∃ c : PairMoverCode, ∀ x, value l c x = s.val x := by
    obtain ⟨hs, hfree, hc, hfix, hprod⟩ := s.property
    obtain ⟨u, w, hu, hb, hp, hf⟩ := block_coordinates s.val hs hfree hc
    have hshape := matching_shape s.val u w hu hfree hb hf hprod
    have hbits {k : ℕ} (ht : u.cycleType = Multiset.replicate k 2) :
        ∃ c : MatchingCode k, ∀ a : Fin 54 × Bool, blockValue c a = (u a.1, a.2 ^^ w a.1) := by
      obtain ⟨bits, hbits⟩ := exists_matchingCode_bits hu ht w hp hf
      let c : MatchingCode k := (⟨u,ht⟩,bits)
      refine ⟨c, fun a => Prod.ext rfl ?_⟩
      exact congrArg (fun b => a.2 ^^ b) (hbits a.1).symm
    rcases hshape with ht | ht
    · obtain ⟨c, he⟩ := hbits ht
      refine ⟨.inl c, ?_⟩
      rintro (a | ⟨i,b⟩)
      · exact (hfix a).symm
      · exact (congrArg Sum.inr (he (i,b))).trans (hb i b).symm
    · obtain ⟨c, he⟩ := hbits ht
      refine ⟨.inr c, ?_⟩
      rintro (a | ⟨i,b⟩)
      · exact (hfix a).symm
      · exact (congrArg Sum.inr (he (i,b))).trans (hb i b).symm
  choose code hc using hcode
  have hinj : Function.Injective code := by
    intro a b hab
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact ((hc a x).symm.trans (congrArg (fun c => value l c x) hab)).trans (hc b x)
  exact (Nat.card_le_card_of_injective code hinj).trans_eq card_pairMoverCode

end Erdos1160.Order24864
